# Examples for the signed-H proofs

Each stem has a Python source, a figure, and exact counts or diagnostics in its text file. The examples illustrate individual proof steps and hypotheses, with the finite check domains reported in their outputs.

Run from this directory with Python 3 and installed NumPy, Matplotlib, and SciPy. The two shared helpers are in the companion's fixed-pad directory. Keep that relative directory structure if moving these files.

    for stem in mahler-seam mahler-pad-lift rank-one-reset compact-reset-control \
                macro-context-drop-control positive-floor-controls \
                bit-round-boundaries bounded-bit-carry ternary-edit-round
    do
        if [ "$stem" = ternary-edit-round ]; then
            python3 -B "$stem.py" || exit
        else
            python3 -B "$stem.py" > "$stem.txt" || exit
        fi
    done

All scripts write their PNG beside the source. The trit-edit script writes its detailed text file itself and prints a three-line summary to standard output. The other scripts print their text files to standard output. Use a writable copy of the companion tree for replay.

| Example | What the replay checks |
| --- | --- |
| mahler-seam | Coefficient profiles and isolated spikes at mixed-radix seams. |
| mahler-pad-lift | Guarded reverse steps for the true pad and two perturbations. |
| rank-one-reset | Prescribed redexes in literal sorts and strict local drops in a rank-one model. |
| compact-reset-control | Compact normalized returns and a comparison with diverging condition numbers. |
| macro-context-drop-control | Literal swap and pad rewrites, finite schedules, and the expected marked-rule budget. |
| positive-floor-controls | Exact score differences before and after adding a constant. The source also uses SciPy to find the coupling and checks the rationalized coefficients exactly. |
| bit-round-boundaries | Rational cover of the left-rule bins and finite literal rounds. |
| bounded-bit-carry | Literal rounds and carry counts for selected heads and tails. |
| ternary-edit-round | Integer guard classes, carry histograms, round sizes, and checked lower bounds. |

The five proofs specify which formal and mathematical claims these examples accompany.
