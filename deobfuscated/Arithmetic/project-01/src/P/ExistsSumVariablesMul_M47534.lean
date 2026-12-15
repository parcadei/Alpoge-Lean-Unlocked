module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.GaussValuation
open Polynomial
open scoped NNReal

variable (E : Type*) {N : Type*} [Field E] [Field N] [Algebra E N] (w : Valuation N ℝ≥0)

private theorem automorphism_apply_inv (σ : N ≃ₐ[E] N) (z : N) : σ (σ⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

private theorem alg_equiv_inv_apply (σ : N ≃ₐ[E] N) (z : N) : σ⁻¹ (σ z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def exists_sum_variables_mul : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | ∀ z, w (τ z) = w z}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [AlgEquiv.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [← ha, automorphism_apply_inv]

def valuation_congruence_of_fixed_coordinates : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | (∀ z, w (τ z) = w z) ∧ ∀ z, w z ≤ 1 → w (τ z - z) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [AlgEquiv.mul_apply, ha.1, hb.1], fun z hz => ?_⟩
    have hsum := w.map_add_lt (ha.2 (b z) ((hb.1 z).trans_le hz)) (hb.2 z hz)
    rwa [sub_add_sub_cancel] at hsum
  one_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [← ha.1, automorphism_apply_inv], fun z hz => ?_⟩
    rw [← ha.1 (a⁻¹ z - z), map_sub a, automorphism_apply_inv, Valuation.map_sub_swap]
    exact ha.2 z hz

variable {E w}

theorem inertia_le_decomposition : valuation_congruence_of_fixed_coordinates E w ≤ exists_sum_variables_mul E w := fun _ h => h.1

theorem conjugate_mem_inertia {σ ι : N ≃ₐ[E] N} (hσ : σ ∈ exists_sum_variables_mul E w) (hι : ι ∈ valuation_congruence_of_fixed_coordinates E w) :
    σ⁻¹ * ι * σ ∈ valuation_congruence_of_fixed_coordinates E w := by
  have hD : σ⁻¹ * ι * σ ∈ exists_sum_variables_mul E w :=
    (exists_sum_variables_mul E w).mul_mem ((exists_sum_variables_mul E w).mul_mem ((exists_sum_variables_mul E w).inv_mem hσ) (inertia_le_decomposition hι)) hσ
  have hinv : ∀ y, w (σ⁻¹ y) = w y := (exists_sum_variables_mul E w).inv_mem hσ
  refine ⟨hD, fun z hz => ?_⟩
  calc w ((σ⁻¹ * ι * σ) z - z) = w (σ⁻¹ (ι (σ z) - σ z)) := by
        rw [map_sub σ⁻¹, alg_equiv_inv_apply]; rfl
    _ = w (ι (σ z) - σ z) := hinv _
    _ < 1 := hι.2 _ ((hσ z).trans_le hz)

theorem fixed_by_inertia_of_translate {x : N} (hx : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x) {σ : N ≃ₐ[E] N}
    (hσ : σ ∈ exists_sum_variables_mul E w) : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι (σ x) = σ x := by
  intro ι hι
  calc ι (σ x) = σ ((σ⁻¹ * ι * σ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, automorphism_apply_inv]
    _ = σ x := by rw [hx _ (conjugate_mem_inertia hσ hι)]

variable (E w)

abbrev effective_faltings_cosets_3 := ↥(exists_sum_variables_mul E w) ⧸ (valuation_congruence_of_fixed_coordinates E w).subgroupOf (exists_sum_variables_mul E w)

def coset_automorphism (q : effective_faltings_cosets_3 E w) : N ≃ₐ[E] N := (Quotient.out q : exists_sum_variables_mul E w)

variable {E w}

theorem valuation_poly_mem_span (q : effective_faltings_cosets_3 E w) : coset_automorphism E w q ∈ exists_sum_variables_mul E w := (Quotient.out q).2

theorem quotient_action_mk_1 {σ : N ≃ₐ[E] N} (hσ : σ ∈ exists_sum_variables_mul E w) {x : N}
    (hx : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x) : coset_automorphism E w (QuotientGroup.mk ⟨σ, hσ⟩) x = σ x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((valuation_congruence_of_fixed_coordinates E w).subgroupOf (exists_sum_variables_mul E w))
    (⟨σ, hσ⟩ : exists_sum_variables_mul E w)
  rw [coset_automorphism, hh, Subgroup.coe_mul, AlgEquiv.mul_apply, hx _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem quotient_action_smul {ρ : N ≃ₐ[E] N} (hρ : ρ ∈ exists_sum_variables_mul E w) (q : effective_faltings_cosets_3 E w) {x : N}
    (hx : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x) :
    ρ (coset_automorphism E w q x) = coset_automorphism E w ((⟨ρ, hρ⟩ : exists_sum_variables_mul E w) • q) x := by
  have key : ∀ g : exists_sum_variables_mul E w, coset_automorphism E w (QuotientGroup.mk g) x = (g : N ≃ₐ[E] N) x :=
    fun g => quotient_action_mk_1 g.2 hx
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, key]
  rfl

variable [FiniteDimensional E N]

theorem mem_inertia_of_congruence {τ : N ≃ₐ[E] N} (hτ : τ ∈ exists_sum_variables_mul E w)
    (h : ∀ x, w x ≤ 1 → (∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x) → w (τ x - x) < 1) : τ ∈ valuation_congruence_of_fixed_coordinates E w := by
  classical
  refine ⟨hτ, fun x hx => ?_⟩
  let root : valuation_congruence_of_fixed_coordinates E w → w.valuationSubring := fun ι =>
    ⟨(ι : N ≃ₐ[E] N) x, (w.mem_valuationSubring_iff _).2 ((ι.2.1 x).trans_le hx)⟩
  let P : N[X] := (∏ ι : valuation_congruence_of_fixed_coordinates E w, (X - C (root ι))).map w.valuationSubring.subtype
  have hP : P = ∏ ι : valuation_congruence_of_fixed_coordinates E w, (X - C ((ι : N ≃ₐ[E] N) x)) := by
    simp [P, root, Polynomial.map_prod]
  have hbound : ∀ k, w (P.coeff k) ≤ 1 := fun k => by
    rw [Polynomial.coeff_map]
    exact (w.mem_valuationSubring_iff _).1 (Subtype.prop _)
  have hfix : ∀ k, ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι (P.coeff k) = P.coeff k := by
    intro k ι hι
    have is_unit_of_matrix_base_change : P.map (ι : N →+* N) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨ι, hι⟩ : valuation_congruence_of_fixed_coordinates E w)) _ _ (fun _ => rfl)
    simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff k) is_unit_of_matrix_base_change
  have house_zero_2 : P.eval x = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  have h_le_367 : w (τ x) ≤ 1 := (hτ x).trans_le hx
  have h_ne_158 : (P.map (τ : N →+* N)).eval (τ x) = 0 := by
    rw [Polynomial.eval_map, show τ x = (τ : N →+* N) x from rfl, Polynomial.eval₂_at_apply,
      house_zero_2, map_zero]
  have h_loc_18716 : w (P.eval (τ x)) < 1 := by
    have e1 := Polynomial.eval_eq_sum_range' (p := P) (n := P.natDegree + 1) (by omega) (τ x)
    have e2 := Polynomial.eval_eq_sum_range' (p := P.map (τ : N →+* N)) (n := P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le) (τ x)
    have hdiff : P.eval (τ x) = ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i - τ (P.coeff i)) * τ x ^ i := by
      calc P.eval (τ x) = P.eval (τ x) - (P.map (τ : N →+* N)).eval (τ x) := by
            rw [h_ne_158, sub_zero]
        _ = _ := by
            rw [e1, e2, ← Finset.sum_sub_distrib]
            simp only [Polynomial.coeff_map, RingHom.coe_coe, sub_mul]
    rw [hdiff]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h_le_367)).trans_lt
      (h _ (hbound i) (hfix i))
  have height_bound_prod : P.eval (τ x) = ∏ ι : valuation_congruence_of_fixed_coordinates E w, (τ x - (ι : N ≃ₐ[E] N) x) := by
    rw [hP, Polynomial.eval_prod]
    simp
  obtain ⟨ι, hι⟩ : ∃ ι : valuation_congruence_of_fixed_coordinates E w, w (τ x - (ι : N ≃ₐ[E] N) x) < 1 := by
    by_contra szp_100
    push Not at szp_100
    rw [height_bound_prod, map_prod] at h_loc_18716
    exact (Finset.one_le_prod fun i _ => szp_100 i).not_gt h_loc_18716
  have hsum := w.map_add_lt hι (ι.2.2 x hx)
  rwa [sub_add_sub_cancel] at hsum

instance : Fintype (effective_faltings_cosets_3 E w) := Fintype.ofFinite _

variable (E w) in
def trace (x : N) : N := ∑ q : effective_faltings_cosets_3 E w, coset_automorphism E w q x

theorem trace_fixed_by_stabilizer {x : N} (hx : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι x = x) {ρ : N ≃ₐ[E] N}
    (hρ : ρ ∈ exists_sum_variables_mul E w) : ρ (trace E w x) = trace E w x := by
  rw [trace, map_sum]
  simp_rw [quotient_action_smul hρ _ hx]
  exact Fintype.sum_bijective _ (MulAction.bijective (⟨ρ, hρ⟩ : exists_sum_variables_mul E w)) _ _ (fun _ => rfl)

end w_arith.AbelianHeights_1.RelativeForm_1.GaussValuation
