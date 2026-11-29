"""Independently exhaust the signed 64-bit endpoint range for the exact k=12 prefix step."""
import json
import math
from pathlib import Path
import subprocess
import tempfile

here=Path(__file__).resolve().parent
logs=Path(tempfile.mkdtemp(prefix="oma396-signed64-"))
end=(2**63)//math.factorial(13)+1
ranges=[(1,250000000),(250000000,850000000),(850000000,end)]
report={"k":12,"maximum_n":2**63-1,"last_multiplier":end-1,"methods":{}}
print(f"Logs: {logs}",flush=True)
for name in ("final-sieve","verify-range"):
    exe=logs/name
    subprocess.run(["clang++","-std=c++17","-O3","-Wall","-Wextra","-Werror",str(here/f"{name}.cpp"),"-o",str(exe)],check=True)
    method=[]
    for k,t,n in [(5,205485,147949199),(6,2641024,13310760959),(7,2743361,110612315519),(8,116081095,42123507753599),(9,2895260575,10506321574559999)]:
        args=[str(exe),str(k),str(t),str(t+1)]
        if name=="final-sieve":args.append("8388608")
        got=subprocess.check_output(args,text=True).strip()
        assert got==f"k={k} n={n} t={t}",got
    for lo,hi in ranges:
        args=[str(exe),"12",str(lo),str(hi)]
        if name=="final-sieve":args.append("8388608")
        with (logs/f"{name}-{lo}.log").open("w") as f:
            got=subprocess.check_output(args,stderr=f,text=True).strip()
        expected=f"No witness for k=12 in [{lo},{hi})"
        if got!=expected:
            raise SystemExit(f"Unexpected result: {got}")
        method.append([lo,hi])
        print(f"{name}: {got}",flush=True)
    report["methods"][name]=method
(logs/"result.json").write_text(json.dumps(report,indent=2)+"\n")
print(f"Both scans agree. {logs/'result.json'}")
