// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="dyn_callback"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i '/pub fn visit(/s/FnMut(\&Word)/FnMut(\&bool)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: borrowed callable signature

pub struct Word(pub u8);

pub fn direct(word: &Word, f: &mut dyn FnMut(&Word)) {
    f(word);
}

pub fn visit(words: &[Word], f: &mut dyn FnMut(&Word)) {
    words.iter().for_each(&mut *f);
    words.iter().for_each(f);
}

pub fn flatten<'a>(words: &'a Option<Vec<Word>>, f: &mut dyn FnMut(&'a Word)) {
    words.iter().flatten().for_each(&mut *f);
}

pub fn nested(words: &[Word], f: &mut dyn FnMut(&Word)) {
    words.iter().for_each(|word| f(word));
}

pub fn shared(words: &[Word], f: &dyn Fn(&Word)) {
    words.iter().for_each(f);
}
