// RUN: not %nanorust-bench compare "%S/Inputs/base.out" "%S/Inputs/dropped-case.out" | %FileCheck --check-prefix=DROPPED "%s"
// RUN: not %nanorust-bench compare "%S/Inputs/base.out" "%S/Inputs/run-failed.out" | %FileCheck --check-prefix=RUN-FAILED "%s"
// RUN: %nanorust-bench compare "%S/Inputs/base.out" "%S/Inputs/improved.out" | %FileCheck --check-prefix=IMPROVED "%s"

// DROPPED: gate metric=runtime_cases key="evm2 bench evm/a nanorust" base=present new=missing status=fail
// DROPPED: gate metric=runtime_geomean key="evm2 bench all nanorust" base=1.200 new=1.000 change=-16.7% status=pass
// DROPPED: gate result=fail failures=1

// RUN-FAILED: gate metric=measurement report=new key="bench repo=evm2 profile=bench spec=all compiler=nanorust status=run_failed" status=fail
// RUN-FAILED-NOT: metric=runtime_cases
// RUN-FAILED: gate result=fail failures=1

// IMPROVED-NOT: status=fail
// IMPROVED: gate metric=runtime_geomean key="evm2 bench all nanorust" base=1.200 new=1.171 change=-2.4% status=pass
// IMPROVED-NOT: status=fail
// IMPROVED: gate result=pass failures=0
