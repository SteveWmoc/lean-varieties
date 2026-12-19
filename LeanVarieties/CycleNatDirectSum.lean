import LeanVarieties.CycleDirectSum
import LeanVarieties.CycleFiniteCodimension

/-!
# Natural codimension grading of algebraic cycles

Every degree occurring in a cycle comes from a generator, so conversion to
natural numbers preserves all the terms in its finite reconstruction.
-/

namespace LeanVarieties

noncomputable section

open scoped Classical DirectSum

universe u

namespace Variety

variable {k : Type u} [Field k] {X : Variety k}

namespace Cycle

/-- Sum a finitely supported family of homogeneous cycles in the ambient group. -/
def assembleNat (X : Variety k) : (⨁ d : ℕ, codimensionCycles X d) →+ X.Cycle :=
  DirectSum.coeAddMonoidHom (codimensionCycles X)

@[simp]
lemma assembleNat_of (d : ℕ) (c : codimensionCycles X d) :
    assembleNat X (DirectSum.of (fun e => codimensionCycles X e) d c) = c :=
  DirectSum.coeAddMonoidHom_of (codimensionCycles X) d c

/-- Projection of an assembled family recovers its coordinate. -/
lemma component_assembleNat (z : ⨁ e : ℕ, codimensionCycles X e) (d : ℕ) :
    component X d (assembleNat X z) = (z d : X.Cycle) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of e c =>
    rw [assembleNat_of]
    have hc : IsHomogeneous (e : ℕ∞) (c : X.Cycle) := component_eq_self_of_mem c.property
    by_cases hed : e = d
    · subst e
      rw [DirectSum.of_eq_same]
      exact hc
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hed)]
      apply hc.component_eq_zero
      exact_mod_cast Ne.symm hed
  | add a b ha hb =>
    simp only [map_add, DirectSum.add_apply, AddSubgroup.coe_add, ha, hb]

/-- The summation map loses no homogeneous coordinate. -/
lemma assembleNat_injective (X : Variety k) : Function.Injective (assembleNat X) := by
  intro a b h
  apply DFinsupp.ext
  intro d
  apply Subtype.ext
  rw [← component_assembleNat a d, ← component_assembleNat b d, h]

/-- Every cycle is the sum of a finitely supported homogeneous family. -/
lemma assembleNat_surjective (X : Variety k) : Function.Surjective (assembleNat X) := by
  intro c
  refine ⟨∑ d ∈ c.degrees, DirectSum.of (fun e => codimensionCycles X e) d.toNat
    ⟨component X d.toNat c, component_mem_codimensionCycles d.toNat c⟩, ?_⟩
  simp only [map_sum, assembleNat_of]
  refine Eq.trans (Finset.sum_congr rfl ?_) (sum_components c)
  intro d hd
  unfold degrees at hd
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
  rw [natCast_toNat_generatorCodimension]

/-- The cycle group is the direct sum of its homogeneous subgroups, indexed by `ℕ`. -/
def natDirectSumEquiv (X : Variety k) : X.Cycle ≃+ ⨁ d : ℕ, codimensionCycles X d :=
  (AddEquiv.ofBijective (assembleNat X) ⟨assembleNat_injective X, assembleNat_surjective X⟩).symm

@[simp]
lemma natDirectSumEquiv_symm_apply (z : ⨁ d : ℕ, codimensionCycles X d) :
    (natDirectSumEquiv X).symm z = assembleNat X z := rfl

/-- Decomposition computes exactly the canonical component in each coordinate. -/
@[simp]
lemma natDirectSumEquiv_apply_coe (c : X.Cycle) (d : ℕ) :
    ((natDirectSumEquiv X c) d : X.Cycle) = component X d c := by
  have h := component_assembleNat (natDirectSumEquiv X c) d
  rw [← natDirectSumEquiv_symm_apply, AddEquiv.symm_apply_apply] at h
  exact h.symm

/-- A homogeneous generator in the direct sum assembleNats to that same cycle. -/
@[simp]
lemma natDirectSumEquiv_of (d : ℕ) (c : codimensionCycles X d) :
    natDirectSumEquiv X (c : X.Cycle) =
      DirectSum.of (fun e => codimensionCycles X e) d c := by
  apply (natDirectSumEquiv X).symm.injective
  rw [AddEquiv.symm_apply_apply, natDirectSumEquiv_symm_apply, assembleNat_of]

end Cycle

end Variety

end

end LeanVarieties
