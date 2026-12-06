"""Claim check on the paper (control K5): every decimal number and every integer of three or
more digits in the body of main.tex must come from a generated macro or table, or be on the
short whitelist of constants quoted from the literature.  A twin of the text with one
hand-typed number planted in it must fail."""
import json, re, sys
WHITELIST = {"0.16": "range proved by Polyanskiy, Rigollet and Yao", "0.25": "their numerical remark",
             "0.66": "test input fixed in the register", "0.70": "test input fixed in the register",
             "0.69": "test input fixed in the register", "0.05": "test input fixed in the register",
             "0.5": "test input fixed in the register", "0.55": "test input of a broken twin",
             "5.2": "name of the model", "2.0": "name of the licence"}
def offending(tex):
    body = tex.split("\\begin{document}", 1)[1].split("\\begin{thebibliography}", 1)[0]
    body = re.sub(r"(?<!\\)%.*", "", body)
    body = re.sub(r"\\begin\{lstlisting\}.*?\\end\{lstlisting\}", "", body, flags=re.S)
    body = re.sub(r"\\(label|ref|eqref|cite|input|includegraphics|url|href)(\[[^\]]*\])?\{[^}]*\}", "", body)
    body = re.sub(r"\\(vspace|hspace|includegraphics)\*?(\[[^\]]*\])?\{[^}]*\}", "", body)
    body = re.sub(r"\[width=[^\]]*\]", "", body)
    found = re.findall(r"(?<![\w.])\d+\.\d+|(?<![\w.\\])\d{3,}(?![\w.])", body)
    return [x for x in found if x not in WHITELIST]
tex = open("../paper/main.tex").read()
bad = offending(tex)
twin = tex.replace("\\section{Discussion}", "\\section{Discussion} The margin is 0.123 here.")
twin_bad = offending(twin)
ok = (not bad) and ("0.123" in twin_bad)
json.dump(dict(hand_typed=bad, twin_caught="0.123" in twin_bad, whitelist=WHITELIST, passed=ok), open("../results/text_check.json", "w"), indent=1)
print("hand-typed numbers:", bad, "| planted twin caught:", "0.123" in twin_bad, "|", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
