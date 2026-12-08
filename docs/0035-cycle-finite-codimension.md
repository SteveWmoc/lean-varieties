# Finite codimension of cycle generators

`CycleFiniteCodimension` removes the possible infinite degree for varieties,
without changing the existing extended-natural grading.

## Comparison with local-ring dimension

For a point x of a scheme, its irreducible closed closure corresponds to x
under mathlib's order isomorphism between irreducible closed sets and points
with the specialization order. Coheight is invariant under this isomorphism.
Mathlib's `ringKrullDim_stalk_eq_coheight` then identifies this degree with
the Krull dimension of the stalk at x.

`generatorCodimension_eq_stalkKrullDim` states this comparison in
`WithBot ℕ∞`, the codomain used by ring Krull dimension.

## Finiteness

The base field is Noetherian, hence its spectrum is locally Noetherian.
The structural map is locally of finite type, so the variety is locally
Noetherian. Every stalk is therefore a Noetherian local ring. Mathlib's
Krull height theorem supplies finite Krull dimension for such rings.

`generatorCodimension_ne_top` and `generatorCodimension_lt_top` exclude
infinite degree. `natCast_toNat_generatorCodimension` shows that taking
the natural-number value loses no information, and
`exists_generatorCodimension_eq_nat` supplies a finite degree for each point.
`component_top_eq_zero` proves the existing infinite-degree projection is zero.

The argument works for reducible, singular and nonreduced varieties and
does not require nonemptiness, smoothness or a fixed relative dimension.
It proves pointwise finite codimension, not a uniform bound on all points
of an arbitrary locally Noetherian scheme.

A direct-sum equivalence indexed only by natural numbers is a separate
step. Rational equivalence, Chow groups and cohomological cycle classes
remain outside this API.
