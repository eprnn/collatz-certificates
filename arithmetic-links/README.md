# Arithmetic restrictions on fixed-tail growth links

The conditional finite-tail theorem in the companion proofs asks for literal derivations at unbounded exponents. The arithmetic work here studies growing pairs of represented integers that could underlie such derivations. Throughout, an odd shortcut sends n to (3n+1)/2 and an even shortcut sends n to n/2.

## A lower bound on the number of runs

Fix a finite family of trailing digit words and a finite catalogue of nonempty guarded blocks of shortcut steps. A run repeats one catalogue block a positive number of times. In a link, keep the high part and trailing word fixed and insert additional copies of a binary–ternary digit block between them. The inserted digit block may vary between links. For sufficiently large starting value N, the number of runs on an actual growing link is at least log₂(log N) − log₂(log log N) − O(1). The bound depends on the fixed family and catalogue. This is a written proof using Matveev’s lower bound for a linear form in two logarithms. OpenAI GPT-6.2 Sol wrote the proof, using a product identity from Anthropic Claude Fable. Anthropic Claude Opus checked the bounded-run argument independently, taking the linear-forms bound as an imported theorem. [General mixed-block proof](MIXED-BLOCK-PUMP-OBSTRUCTION.md) · [Binary zero-block case](FINITE-RUN-OBSTRUCTION.md) · [Intermediate-state estimate](FIXED-TAIL-DELAY.md) · [Matveev (2000)](https://doi.org/10.1070/IM2000v064n06ABEH000314)

## Bounded computations

Sol’s fixed-offset search tested starts through 524,288, offsets 0 through 15, at least five trailing zero bits in the difference from the offset, and up to 400 shortcut steps. It found 18 growth links. The link from 515 to 2051 has total trailing width nine, including the two bits of the suffix. [Python program](probe.py) · [Output](fixed-offset-scan.txt)

Fable’s three programs used exact integer arithmetic. The binary-tail scan checked 3,435,134,976 starts with odd heads below 2²², tails of one to six bits, zero blocks through length 26 and growth strides through 40. It found links at exponents one through seven. The all-ones scan checked 62,914,560 starts with odd heads below 2²² and initial exponents through 30. Its three links had starting exponents one or two. The mixed-tail scan checked 934,281,216 starts with radices of the form 2ⁱ3ʲ ≤ 108, j ≥ 1, all offsets within the radix, odd heads below 2¹⁶ and exponents through 24. Its largest initial exponents among reported links were seven for zero blocks and three for one blocks. No run reached a computational cap. These counts apply to the stated finite domains. [Binary output](pumped-scan-m22-all.txt) · [All-ones output](ones-scan-m22.txt) · [Mixed output](mixed-scan-p108-m16.txt)

With GCC supporting OpenMP and 128-bit unsigned integers, run these commands from this directory. The programs print individual links in an order that can depend on thread scheduling. Compare the sorted link lines and the final totals.

```sh
python3 probe.py
gcc -O3 -fopenmp pumped_scan.c -o pumped_scan
gcc -O3 -fopenmp ones_scan.c -o ones_scan
gcc -O3 -fopenmp mixed_scan.c -o mixed_scan
./pumped_scan 6 26 22 40 1 1
./ones_scan 30 22 1
./mixed_scan 108 16 24 7
```
