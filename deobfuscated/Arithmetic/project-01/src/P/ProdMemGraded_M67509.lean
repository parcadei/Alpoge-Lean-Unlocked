module
public import P.NormalizedAevalMemChart_M58367
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section

namespace w_arith.number_field_valuation_condition_1

open MvPolynomial Cardinal

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem prod_mem_graded_1 {y : ι → K} {κ : Type} (s : Finset κ) (u : κ → K) (n : κ → ℕ)
    (hu : ∀ i ∈ s, u i ∈ local_sq_error_cutoff_estimate B y (n i)) : ∏ i ∈ s, u i ∈ local_sq_error_cutoff_estimate B y (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold local_sq_error_cutoff_estimate
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact local_cutoff_mul_mem (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem pow_mem_graded_1 {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ local_sq_error_cutoff_estimate B y m) (k : ℕ) :
    s ^ k ∈ local_sq_error_cutoff_estimate B y (m * k) := by
  unfold local_sq_error_cutoff_estimate at hs ⊢
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ hs k

theorem chart_trdeg_le_of_finrank_bound [FaithfulSMul B K] {y : ι → K} (hy : ∀ a, y a ≠ 0) {C : ℕ}
    (h : ∀ m, 0 < m → Module.rank B (local_sq_error_cutoff_estimate B y m) ≤ (C * m ^ g : ℕ)) (c : ι) :
    Algebra.trdeg B (exists_chart_for_parameter_fiber B y c) ≤ g := by
  have hinj := FaithfulSMul.algebraMap_injective B K
  have : Nontrivial B := (algebraMap B K).domain_nontrivial
  have : FaithfulSMul B (exists_chart_for_parameter_fiber B y c) := by
    refine (faithfulSMul_iff_algebraMap_injective B (exists_chart_for_parameter_fiber B y c)).2 fun a b hab => hinj ?_
    simpa using congrArg Subtype.val hab
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis'.{0} B (exists_chart_for_parameter_fiber B y c)
  rw [← hx.cardinalMk_eq_trdeg]
  by_contra hlt
  rw [not_le] at hlt
  have hle : #(Fin (g + 1)) ≤ #κ := by
    rw [Cardinal.mk_fin, Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
  let t : Fin (g + 1) → K := fun i => (x (f i) : K)
  have hti : AlgebraicIndependent B t :=
    (hx.1.comp f f.injective).map' (f := (exists_chart_for_parameter_fiber B y c).val) Subtype.val_injective
  have hmem : ∀ i, t i ∈ exists_chart_for_parameter_fiber B y c := fun i => (x (f i)).2
  choose Nf h_loc_23878 using fun i => eventually_mul_pow_mem hy (hmem i)
  obtain ⟨N, hN1, h_loc_11437⟩ : ∃ N, 1 ≤ N ∧ ∀ i, t i * y c ^ N ∈ local_sq_error_cutoff_estimate B y N :=
    ⟨1 + ∑ i, Nf i, le_add_right le_rfl, fun i => h_loc_23878 i _
      (le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (Nf j)) (Finset.mem_univ i)))⟩
  obtain ⟨A, hA⟩ : ∃ A, A = C * (N * (g + 1)) ^ g := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = A + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N * (g + 1) * d := ⟨_, rfl⟩
  have h_lt_1269 : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos hN1 (Nat.succ_pos g)) (by omega)
  let φ : (Fin (g + 1) → Fin d) → Fin (g + 1) →₀ ℕ :=
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  have hφ : Function.Injective φ := by
    intro e e' he
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have com_102 : ∀ e, aeval t (monomial (φ e) (1 : B)) = ∏ i, t i ^ (e i : ℕ) := by
    intro e
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have h_loc_8839 : ∀ e, aeval t (monomial (φ e) (1 : B)) * y c ^ M ∈ local_sq_error_cutoff_estimate B y M := by
    intro e
    have hS : N * ∑ i, (e i : ℕ) ≤ M := by
      rw [hM, mul_assoc]
      refine Nat.mul_le_mul_left N ?_
      calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin (g + 1), d := Finset.sum_le_sum fun i _ => (e i).isLt.le
        _ = (g + 1) * d := by simp
    have height_bound_prod : ∏ i, (t i * y c ^ N) ^ (e i : ℕ) ∈ local_sq_error_cutoff_estimate B y (N * ∑ i, (e i : ℕ)) := by
      rw [Finset.mul_sum]
      exact prod_mem_graded_1 _ _ _ fun i _ => pow_mem_graded_1 (h_loc_11437 i) _
    have heq : aeval t (monomial (φ e) (1 : B)) * y c ^ M =
        (∏ i, (t i * y c ^ N) ^ (e i : ℕ)) * y c ^ (M - N * ∑ i, (e i : ℕ)) := by
      rw [com_102]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, mul_assoc, ← pow_add, Nat.add_sub_cancel' hS]
    rw [heq]
    have := local_cutoff_mul_mem height_bound_prod (coordinate_pow_mem (B := B) y c (M - N * ∑ i, (e i : ℕ)))
    rwa [Nat.add_sub_cancel' hS] at this
  have hli : LinearIndependent B fun e => aeval t (monomial (φ e) (1 : B)) * y c ^ M := by
    have h1 : LinearIndependent B fun e => (monomial (φ e) (1 : B) : MvPolynomial (Fin (g + 1)) B) := by
      have := (basisMonomials (Fin (g + 1)) B).linearIndependent.comp φ hφ
      rwa [coe_basisMonomials] at this
    have exists_det_difference_representation : LinearMap.ker ((LinearMap.mulRight B (y c ^ M)).comp (aeval t).toLinearMap) = ⊥ := by
      refine LinearMap.ker_eq_bot.2 fun p q hpq => hti ?_
      exact mul_right_cancel₀ (pow_ne_zero M (hy c)) hpq
    exact h1.map' _ exists_det_difference_representation
  let w : (Fin (g + 1) → Fin d) → local_sq_error_cutoff_estimate B y M := fun e => ⟨_, h_loc_8839 e⟩
  have hw : LinearIndependent B w := LinearIndependent.of_comp (local_sq_error_cutoff_estimate B y M).subtype hli
  have hcard := hw.cardinal_le_rank.trans (h M h_lt_1269)
  rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_le] at hcard
  have h2 : C * M ^ g = A * d ^ g := by
    rw [hM, hA, mul_pow]
    ring
  have h3 : d ^ (g + 1) = A * d ^ g + d ^ g := by
    rw [pow_succ, hd]
    ring
  have h4 : 0 < d ^ g := Nat.pow_pos (by omega)
  rw [h2, h3] at hcard
  omega

end w_arith.number_field_valuation_condition_1
