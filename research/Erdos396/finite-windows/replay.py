"""Independently exhaust the signed 64-bit range for k=11 or k=12."""
import argparse
import json
import math
from pathlib import Path
import subprocess
import tempfile

here=Path(__file__).resolve().parent
logs=Path(tempfile.mkdtemp(prefix="oma396-signed64-"))
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--k",type=int,choices=(11,12),default=12)
parser.add_argument("--unsigned",action="store_true",help="Check all unsigned 64-bit endpoints at k=11.")
parser.add_argument("--controls-only",action="store_true",help="Compile and run known positive witnesses without running the exhaustive scan.")
args=parser.parse_args()
k_target=args.k
unsigned=args.unsigned
if unsigned and k_target!=11: parser.error("--unsigned requires --k 11")
args_only=args.controls_only
end=(2**63)//math.factorial(k_target+1)+1
ranges12=[(1,250000000),(250000000,850000000),(850000000,end)]
ranges11_primary=[(1,160000000),(160000000,600000000),(600000000,1600000000),(1600000000,3500000000),(3500000000,8500000000),(8500000000,end)]
ranges11_secondary=[(1,1000000000),(1000000000,5000000000),(5000000000,10000000000),(10000000000,end)]
if unsigned:
    unsigned_end=(2**64)//math.factorial(12)+1
    ranges11_primary.append((end,unsigned_end))
    ranges11_secondary.extend([(end,25000000000),(25000000000,32000000000),(32000000000,unsigned_end)])
    end=unsigned_end
report={"k":k_target,"maximum_n":(2**64-1 if unsigned else 2**63-1),"last_multiplier":end-1,"methods":{}}
print(f"Logs: {logs}",flush=True)
for name in ("final-sieve","verify-range"):
    exe=logs/name
    source=here/f"{name}.cpp"
    if unsigned:
        source=here/("unsigned-sieve.cpp" if name=="final-sieve" else "verify-unsigned-range.cpp")
    elif k_target==11 and name=="verify-range":
        source=logs/"verify-range-wide.cpp"
        text=(here/"verify-range.cpp").read_text()
        assert "constexpr unsigned chunk=8388608;" in text
        source.write_text(text.replace("constexpr unsigned chunk=8388608;","constexpr unsigned chunk=33554432;"))
    subprocess.run(["clang++","-std=c++17","-O3","-Wall","-Wextra","-Werror",str(source),"-o",str(exe)],check=True)
    method=[]
    for k,t,n in [(5,205485,147949199),(6,2641024,13310760959),(7,2743361,110612315519),(8,116081095,42123507753599),(9,2895260575,10506321574559999)]:
        args=[str(exe),str(k),str(t),str(t+1)]
        if name=="final-sieve":args.append("8388608")
        got=subprocess.check_output(args,text=True).strip()
        assert got==f"k={k} n={n} t={t}",got
    if args_only:
        report["methods"][name]="controls passed"
        continue
    ranges=ranges12 if k_target==12 else (ranges11_primary if name=="final-sieve" else ranges11_secondary)
    for lo,hi in ranges:
        args=[str(exe),str(k_target),str(lo),str(hi)]
        if name=="final-sieve":args.append("8388608")
        with (logs/f"{name}-{lo}.log").open("w") as f:
            got=subprocess.check_output(args,stderr=f,text=True).strip()
        expected=f"No witness for k={k_target} in [{lo},{hi})"
        if got!=expected:
            raise SystemExit(f"Unexpected result: {got}")
        method.append([lo,hi])
        print(f"{name}: {got}",flush=True)
    report["methods"][name]=method
(logs/"result.json").write_text(json.dumps(report,indent=2)+"\n")
print(("Both positive-control suites passed. " if args_only else "Both scans agree. ")+str(logs/"result.json"))
