# The period of a modular shift

For a positive modulus `n` and any step `d`, let `g = gcd(n,d)`. A shift
returns to its starting point after `k` steps exactly when `n` divides
`d·k`. Dividing `n` and `d` by `g` gives coprime integers, so Euclid's
lemma gives the equivalent condition `n/g ∣ k`.

`Order.GCDPeriod.Modulus.forward` and `backward` prove the two implications
constructively using the standard library's coprimality and divisibility
lemmas. `period` shows that `n/g` is a period; `minimal` shows that it is
at most every positive period. For example, step 8 modulo 12 has period 3.
This arithmetic criterion is a prerequisite for an orbit decomposition; it
does not itself construct the orbits. Euclid's lemma appears in [Euclid,
*Elements*, Book VII, Proposition 30](https://mathcs.clarku.edu/~djoyce/java/elements/bookVII/propVII30.html).

A starting position does not change the period. For example, starting at
5 and taking three steps of size 8 modulo 12 returns to 5. The theorems
`return-forward` and `return-backward` prove the general equivalence
`(x + d·k) mod n = x mod n` if and only if `n/gcd(n,d)` divides `k`.
Their proof cancels the starting position in modular equality and applies
the divisibility criterion above. The statement covers zero shifts and
arbitrary natural-number representatives of the starting position.

The period also determines how many distinct positions appear before the
first return. `visits-injective` proves that visit indices below `n/g` give
distinct residues. If visits `k ≤ l` coincide, `ordered-collision` applies
the return criterion at visit `k`: `n/g` divides `l − k`. When both indices
are below `n/g`, that difference is smaller than `n/g`, so it must be zero.
For step 8 modulo 12, the first three visits from 5 are 5, 1 and 9. This
proves distinctness within an orbit; an enumeration of all orbits remains
a separate result.
