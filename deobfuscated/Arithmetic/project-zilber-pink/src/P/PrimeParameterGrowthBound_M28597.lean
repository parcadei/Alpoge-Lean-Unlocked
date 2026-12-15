import P.AdmissibleScale_M54950

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite eventually_iff_affine_relations le_threshold_of_le_million)
open w_arith.E.PrimePowerResidues (residue_model_condition_1 exists_normalized_moment_bounds)

namespace prime_residue_condition_of_residue_bound

theorem depth_le_explicit_bound {J t : ℝ} {n k : ℕ} (blo_104 : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg blo_104]) hk) (by norm_num)).trans h

theorem sqrt_four_mul_le_div_add {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem exists_discriminant_log_bound {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * real_residue_estimate t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * real_residue_estimate t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold real_residue_estimate; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem prime_parameter_growth_bound {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_four_mul_le_div_add ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end prime_residue_condition_of_residue_bound

open prime_residue_condition_of_residue_bound in
theorem moment_bound_of_size_estimates (sizes : residue_prime_bound_1) {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (h : d.UniformBoxBounds 2000) (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), NormalizedMomentBounds (p := p) (A.res p) n η Λ → Prop}
    (exists_nonsingular_derivative_matrix : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 → (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : NormalizedMomentBounds (p := p) (A.res p) n η Λ, (𝒥.normalized_moment_condition_1 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S : EquivariantResidueModel (p := p) (A.res p) n l η,
        PrimePowerResidues.residue_model_condition_1 S ∧ ∀ (j : Fin n) E, siegel_uniformization_1 E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.exi_102 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t) (blo_104 : t ^ (residue_index n * 530) ≤ J)
    (h_linIndep_45 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Pri_100.moment_bound_condition d Q n 10 2 (residue_index n) (residue_index n * 530) J t := by
  have hb : 1 ≤ residue_index n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ residue_index n - 1 ∧
      mem_sup_multiples_iff 2000 n + 4 ≤ residue_index n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ residue_index n * 530 := by
    unfold residue_index; omega
  have m₁ : n ≤ mem_sup_multiples_iff 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ mem_sup_multiples_iff 2000 n := le_max_right _ _
  have m₃ : 10 ≤ mem_sup_multiples_iff 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : Ari_100 := ⟨mem_sup_multiples_iff 2000 n, residue_index n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Pri_100.has_normalized_inverse_data (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Pri_100.has_normalized_inverse_data (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := eventually_iff_affine_relations.1 ((w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega)).and (w_arith.Pri_100.eventually_scale_bounds.and
    (w_arith.Pri_100.eventually_mul_pow_le_scale 2 1 (le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))))
  have place_mul_norm_pow_le_one : (7 : ℝ) ≤ t := (le_threshold_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have h_le_6825 : (7 : ℝ) ≤ J :=
    place_mul_norm_pow_le_one.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans blo_104)
  have exh_100 : Real.log J ≤ t := by
    have := depth_le_explicit_bound (k := 1) (by linarith) hn h_linIndep_45
    linarith [sqrt_four_mul_le_div_add (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ residue_index n / 2 ≤ l → l ≤ t ^ residue_index n → Ari_100.AffineRelationSystem ⟨J, l⟩ := fun l hl hl' => by
    have ten_101 : t ^ (residue_index n - 1) ≤ l :=
      calc t ^ (residue_index n - 1) = t ^ (residue_index n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (residue_index n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ residue_index n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, ten_101, ?_, exh_100⟩
    calc l ^ 530 ≤ (t ^ residue_index n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) ten_101) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, hom_200 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have complex_coordinates : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    exists_nonsingular_derivative_matrix p _ Λ hη complex_coordinates (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (h_le_6825.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_le_of_size_bound => ?_⟩
  have h_loc_2816 := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.FinitePlacePairing ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (residue_index n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depth_le_explicit_bound (k := (j : ℕ) + 1) (by linarith) hj h_linIndep_45
  have adm : PrimePowerResidues.BoundedAdjointLattice n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, h_loc_2816⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) h_linIndep_45 ((j : ℕ) + 1) hj z hz₀ hz' L log_height_le_of_size_bound
  have hlo_101 := exists_discriminant_log_bound (show 1 ≤ t by linarith) hdj
  obtain ⟨reduction_of_canonical_height_hypotheses, h_loc_9509, hlo_168⟩ := hl.mono (h_arg_6303 := eval_append_rename_right ⟨J, l⟩ 5) (e' := eval_append_rename_right ⟨J, l⟩ 5) hlo_101 hlo_101
  refine ⟨y, reduction_of_canonical_height_hypotheses, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_loc_9509, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := prime_parameter_growth_bound (b := residue_index n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite, w_arith.Pri_100.weight_pairing_of_twisted_conjugacy, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_loc_1795 : DependsOn (fun ω => E ω ≠ derivation_residue_set _ L ω) (I : Set prime_measure_index) := fun ω ω' hω => by
      simp only [derivation_residue_set, depends_on_iff_kernel_condition.2 hI hω, depends_on_iff_kernel_condition.2 hI' hω]
    have := hlo_168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (event_weight_eq_finite_weight h_loc_1795).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [w_arith.Pri_100.eval_append_rename_right, e_t]; linarith)

theorem prime_residue_condition_holds : prime_residue_condition_of_residue_bound := fun sizes A d h n J t =>
  moment_bound_of_size_estimates @sizes d h n J t fun p η Λ => exists_normalized_moment_bounds (p := p) (A.res p) n η Λ

end w_arith.E.PrimeResidueEstimates
