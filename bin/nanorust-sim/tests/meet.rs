use nanorust::cas_core::LeaseShard;
use nanorust::meet::{Answer, Ask, MEET_RENEW_MILLISECONDS, MEET_TTL_MILLISECONDS_DEFAULT, Meet, Seen, Step, Table, Verb};
use nanorust::sha256::digest;

const A: u128 = 1;
const B: u128 = 2;
const GRANTED: Answer = Answer::Granted {
    ttl_ms: MEET_TTL_MILLISECONDS_DEFAULT,
};

fn ask(verb: Verb, holder: u128) -> Ask {
    Ask {
        verb,
        holder,
        ttl_ms: MEET_TTL_MILLISECONDS_DEFAULT,
    }
}

fn servers() -> impl FnMut(Ask, u64) -> Answer {
    let key = digest(b"build");
    let mut table = Table::default();
    let mut shard = LeaseShard::new(1);
    move |request, now_ms| {
        let answer = shard.decide(&key, &request, now_ms);
        assert_eq!(table.decide(&key, &request, now_ms), answer, "{request:?} at {now_ms} ms");
        answer
    }
}

#[test]
fn late_renew_after_release() {
    for late in [false, true] {
        let mut deliver = servers();
        let claim = deliver(ask(Verb::Claim, A), 0);
        let sent_ms = MEET_RENEW_MILLISECONDS;
        let pending = ask(Verb::Renew, A);
        let release = ask(Verb::Release, A);
        let (order, expected) = if late {
            ([release, pending], [Answer::Released, Answer::Lost])
        } else {
            ([pending, release], [GRANTED, Answer::Released])
        };
        let responses = [deliver(order[0], sent_ms + 1), deliver(order[1], sent_ms + 2)];
        let start_ms = sent_ms + 3;
        let mut waiter = Meet::new(true, false, 0);
        assert_eq!(waiter.next(Seen::Start, 0), Step::Claim);
        let first = deliver(ask(Verb::Claim, B), start_ms);
        let mut answer = first;
        while let Answer::Held { retry_ms } = answer {
            let Step::Wait { .. } = waiter.next(Seen::Held { retry_ms }, waiter.waited_ms()) else {
                panic!("waiter gave up");
            };
            answer = deliver(ask(Verb::Claim, B), start_ms + waiter.waited_ms());
        }
        let waited_ms = waiter.waited_ms();
        println!(
            "A claim={claim:?}, sent renew at {sent_ms}, {:?}={responses:?}, \
             B at {start_ms}={first:?}, retries={}, wait={waited_ms} ms, final={answer:?}",
            order.map(|request| request.verb),
            waiter.polls()
        );
        assert_eq!(claim, GRANTED);
        assert_eq!(answer, GRANTED);
        assert_eq!(waiter.next(Seen::Granted, waited_ms), Step::Lookup);
        assert_eq!(waiter.next(Seen::Matched, waited_ms), Step::Restore);
        assert_eq!(deliver(pending, start_ms + waited_ms + 1), Answer::Lost);
        assert_eq!(deliver(ask(Verb::Renew, B), start_ms + waited_ms + 2), GRANTED);
        assert_eq!(responses, expected);
        assert_eq!((first, waiter.polls(), waited_ms), (GRANTED, 0, 0));
    }
}

#[test]
fn renewal_requires_a_live_lease() {
    for now_ms in [MEET_TTL_MILLISECONDS_DEFAULT, 2 * MEET_TTL_MILLISECONDS_DEFAULT] {
        let mut deliver = servers();
        assert_eq!(deliver(ask(Verb::Claim, A), 0), GRANTED);
        assert_eq!(deliver(ask(Verb::Renew, A), now_ms), Answer::Lost);
        assert_eq!(deliver(ask(Verb::Claim, B), now_ms), GRANTED);
    }

    let mut restarted = servers();
    assert_eq!(restarted(ask(Verb::Renew, A), 0), Answer::Lost);
    assert_eq!(restarted(ask(Verb::Claim, B), 0), GRANTED);
}

#[test]
fn child_renews_inherited_lease_until_release() {
    let mut deliver = servers();
    let parent = ask(Verb::Claim, A);
    assert_eq!(deliver(parent, 0), GRANTED);
    let child = ask(Verb::Renew, parent.holder);
    assert_eq!(deliver(child, MEET_RENEW_MILLISECONDS), GRANTED);
    let now_ms = MEET_TTL_MILLISECONDS_DEFAULT;
    assert!(matches!(deliver(ask(Verb::Claim, B), now_ms), Answer::Held { .. }));
    assert_eq!(deliver(ask(Verb::Release, child.holder), now_ms), Answer::Released);
    assert_eq!(deliver(ask(Verb::Claim, B), now_ms), GRANTED);
    assert_eq!(deliver(ask(Verb::Renew, parent.holder), now_ms + 1), Answer::Lost);
}
