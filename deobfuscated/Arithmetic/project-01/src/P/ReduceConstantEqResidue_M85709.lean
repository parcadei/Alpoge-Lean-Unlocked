module

public import P.GradedCoefficientSystem_M93039
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.GaussValuation
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem reduce_constant_eq_residue (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem valuation_lt_one_of_residue_zero {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← reduce_constant_eq_residue] at hx
  exact (reduce_eq_zero_iff ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem valuation_sub_le_one_1 {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem map_coeff_prod_linear {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem log_space_density_pushforward {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem valuation_split_product_coeff_le_one {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [log_space_density_pushforward S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem coeff_sub_lt_one_of_reduce_eq {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [log_space_density_pushforward S a ha, log_space_density_pushforward S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply valuation_lt_one_of_residue_zero
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (GradedCoefficientSystem w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← reduce_constant_eq_residue, ← reduce_constant_eq_residue]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem valuation_eval_lt_one_of_close_root {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (tan_101 : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) tan_101, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => valuation_sub_le_one_1 hy1 (ha q))).trans_lt h0

private theorem valuation_derivative_of_unique_close_root {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (tan_101 : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (eva_108 : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ tan_101]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (valuation_sub_le_one_1 hy1 (ha q))
      (not_lt.1 (eva_108 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have com_108 : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, tan_101⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => valuation_sub_le_one_1 hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ com_108), main]
theorem exists_approximate_root {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ exists_sum_variables_mul E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : effective_faltings_cosets_3 E w → N := fun q => coset_automorphism E w q y
  have dimension_eq : ∀ q, w (F q) ≤ 1 := fun q => ((valuation_poly_mem_span q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι (F q) = F q := fun q => fixed_by_inertia_of_translate hy (valuation_poly_mem_span q)
  let one : effective_faltings_cosets_3 E w := QuotientGroup.mk (⟨1, (exists_sum_variables_mul E w).one_mem⟩ : exists_sum_variables_mul E w)
  have bounded_field_representation_one : F one = y := (quotient_action_mk_1 (exists_sum_variables_mul E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (effective_faltings_cosets_3 E w) := ⟨one⟩
  let r : effective_faltings_cosets_3 E w → GradedCoefficientSystem w := fun q => reduce w (F q)
  have h_loc_19040 : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    reduce_eq_iff_valuation_sub_lt_one (dimension_eq p) (dimension_eq q)
  let complexity_select_option : effective_faltings_cosets_3 E w → effective_faltings_cosets_3 E w := fun q => Function.invFun r (r q)
  have aeval_factorization : ∀ q, r (complexity_select_option q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (effective_faltings_cosets_3 E w) := Finset.univ.image complexity_select_option
  have h_mem_1878 : ∀ q, complexity_select_option q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, complexity_select_option q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (complexity_select_option p)) = Function.invFun r (r p)
    rw [aeval_factorization]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have tan_101 : complexity_select_option one ∈ S := h_mem_1878 one
  have h0 : w (y - F (complexity_select_option one)) < 1 := by
    have h := (h_loc_19040 _ _).1 (aeval_factorization one)
    rwa [bounded_field_representation_one, ← neg_sub, Valuation.map_neg] at h
  have eva_108 : ∀ q ∈ S, q ≠ complexity_select_option one → ¬ w (y - F q) < 1 := by
    intro q hq h_ne_zero_80 h
    refine h_ne_zero_80 (hinj q hq _ tan_101 ?_)
    rw [aeval_factorization, h_loc_19040, bounded_field_representation_one, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨valuation_split_product_coeff_le_one S F dimension_eq i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, valuation_eval_lt_one_of_close_root dimension_eq hy1 tan_101 h0, valuation_derivative_of_unique_close_root dimension_eq hy1 tan_101 h0 eva_108⟩
  · rw [map_coeff_prod_linear]
    simp only [fun q => hFI q ι hι]
  · let ρ' : exists_sum_variables_mul E w := ⟨ρ, hρ⟩
    have h_loc_20528 : ∀ q, ρ (F q) = F (ρ' • q) := fun q => quotient_action_smul hρ q hy
    let t : effective_faltings_cosets_3 E w → effective_faltings_cosets_3 E w := fun q => complexity_select_option (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (complexity_select_option (ρ' • p)) = r (complexity_select_option (ρ' • q)) at h1
      rw [aeval_factorization, aeval_factorization, h_loc_19040, ← h_loc_20528, ← h_loc_20528, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((h_loc_19040 p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => h_mem_1878 _)
        (Finset.card_image_of_injOn ht).ge
    have h_le_562 : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [map_coeff_prod_linear, ← h_le_562]
    simp only [h_loc_20528]
    exact coeff_sub_lt_one_of_reduce_eq S _ _ (fun q => dimension_eq _) (fun q => dimension_eq _)
      (fun q _ => (aeval_factorization (ρ' • q)).symm) i

end w_arith.AbelianHeights_1.RelativeForm_1.GaussValuation
