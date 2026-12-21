# Point stabilizers in torsion-free barely transitive actions

In a faithful, transitive action of a nontrivial torsion-free group in which every proper subgroup has finite orbits, no point stabilizer has a cyclic subgroup of finite index. This is a necessary condition for Hartley’s existence question. [Kourovka Notebook, Problem 15.21](https://arxiv.org/html/1401.0300v52#p665.1) · [Frozen Lean target](../../lean/targets/proposition/Target.lean) · [Earlier finite-index reduction](https://github.com/lean4human/L4H-20261217-181913-3A07-TorsionFreeBarelyTransitive/issues/2#issuecomment-7819952683)

A nonidentity central element $z$ would have a finite cycle through every point. In detail, $\langle z^2\rangle$ is proper because $z$ has infinite order and is outside it. So some positive power of $z^2$ fixes the base point. Centrality and transitivity make that power fix all points, contradicting faithfulness and torsion-freeness. Thus the group is centerless.

Suppose some point stabilizer has a finite-index cyclic subgroup $C$. The orbit–stabilizer index condition implies that every proper subgroup intersects $C$ in finite index. Every proper subgroup is therefore virtually cyclic, and torsion-freeness makes it commutative. For that step, a normal finite-index cyclic subgroup is central. Each nonidentity element fixes one of its own nonidentity powers in the normal cyclic subgroup, and an automorphism of an infinite cyclic group fixing a nonidentity element is the identity. The transfer to the center sends an element to its power of exponent equal to the index of the center. It is injective by torsion-freeness.

Since the original group is centerless and nontrivial, choose two noncommuting elements. They generate the whole group since all proper subgroups are commutative. Both elements have positive powers in $C$ by the finite-index condition on cyclic subgroups. Those powers have a common nonidentity power because $C$ is cyclic. That element commutes with both generators, contradicting the trivial center.

For a boundary check, the translation action of $\mathbb Z$ on itself is faithful and transitive with trivial stabilizers. Its proper subgroup $2\mathbb Z$ has the infinite orbit $2\mathbb Z$ through zero.

## Verification

Run `lean --trust=0 -DwarningAsError=true CyclicStabilizer.lean` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit for `BarelyTransitive.stabilizer_not_virtually_cyclic` lists `propext`, `Classical.choice` and `Quot.sound`. Original material is available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
