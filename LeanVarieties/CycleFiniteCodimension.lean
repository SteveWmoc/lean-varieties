import LeanVarieties.CycleComponents
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Finite codimension of cycle generators

The coheight of an irreducible closed subset agrees with the Krull dimension
of the local ring at its generic point. On a variety this local ring is
Noetherian, so Krull's height theorem excludes infinite codimension.
-/

namespace LeanVarieties

noncomputable section

open AlgebraicGeometry

universe u

namespace Variety

variable {k : Type u} [Field k] {X : Variety k}

namespace Cycle

/-- The geometric codimension agrees with the dimension of the generic-point stalk. -/
lemma generatorCodimension_eq_stalkKrullDim (x : X.toScheme) :
    (generatorCodimension x : WithBot ℕ∞) = ringKrullDim (X.toScheme.presheaf.stalk x) := by
  rw [ringKrullDim_stalk_eq_coheight]
  have h : generatorCodimension x = Order.coheight x := by
    exact Order.coheight_orderIso (irreducibleSetEquivPoints (α := X.toScheme)).symm x
  exact congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) h

/-- Every generator has finite codimension: its stalk is a Noetherian local ring. -/
lemma generatorCodimension_ne_top (x : X.toScheme) :
    generatorCodimension x ≠ ⊤ := by
  have : IsLocallyNoetherian X.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian X.structureMap
  have h : ringKrullDim (X.toScheme.presheaf.stalk x) ≠ ⊤ := ringKrullDim_ne_top
  intro hx
  apply h
  rw [← generatorCodimension_eq_stalkKrullDim x, hx, WithBot.coe_top]

/-- Generator codimensions are strictly below infinity. -/
lemma generatorCodimension_lt_top (x : X.toScheme) :
    generatorCodimension x < ⊤ :=
  (generatorCodimension_ne_top x).lt_top

/-- Recover the original degree from its natural-number value without truncation. -/
lemma natCast_toNat_generatorCodimension (x : X.toScheme) :
    (↑(generatorCodimension x).toNat : ℕ∞) = generatorCodimension x :=
  ENat.natCast_toNat (generatorCodimension_ne_top x)

/-- Every generator has a natural-number codimension. -/
lemma exists_generatorCodimension_eq_nat (x : X.toScheme) :
    ∃ p : ℕ, generatorCodimension x = (p : ℕ∞) :=
  ⟨(generatorCodimension x).toNat, (natCast_toNat_generatorCodimension x).symm⟩

/-- The existing projection to the infinite-codimension component is zero. -/
@[simp]
lemma component_top_eq_zero (c : X.Cycle) : component X ⊤ c = 0 := by
  apply Cycle.ext
  intro x
  simp [generatorCodimension_ne_top x]

end Cycle

end Variety

end

end LeanVarieties
