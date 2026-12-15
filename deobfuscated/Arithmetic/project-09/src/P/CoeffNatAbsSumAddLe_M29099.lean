import P.ReflectedPolynomialDerivationBound_M68923
import P.CoeffNatAbsSumAddLe_M24777
import P.CoeffLinearForm_M67233

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

namespace local_coefficient_sup_bound

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem coe_107 (p p' : MvPolynomial σ K) : mvp_100 v (p + p') ≤ mvp_100 v p + mvp_100 v p' := by
  classical
  have hsum : ∀ (r : MvPolynomial σ K) (S : Finset (σ →₀ ℕ)), r.support ⊆ S →
      mvp_100 v r = ∑ μ ∈ S, v (r.coeff μ) :=
    fun r S h => Finset.sum_subset h fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  rw [hsum _ _ support_add, hsum p _ Finset.subset_union_left, hsum p' _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

theorem sum_101 {α : Type} (s : Finset α) (f : α → MvPolynomial σ K) :
    mvp_100 v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvp_100 v (f i) :=
  Finset.le_sum_of_subadditive _ (by simp [mvp_100]) (coe_107 v) _ _

theorem absolute_size_C_mul_le (c : K) (p : MvPolynomial σ K) : mvp_100 v (C c * p) ≤ v c * mvp_100 v p := by
  have hsub : (C c * p).support ⊆ p.support := fun μ hμ =>
    mem_support_iff.mpr (right_ne_zero_of_mul (by simpa only [coeff_C_mul] using mem_support_iff.mp hμ))
  calc mvp_100 v (C c * p) ≤ ∑ μ ∈ p.support, v ((C c * p).coeff μ) := by
        unfold mvp_100
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = v c * mvp_100 v p := by simp only [coeff_C_mul, map_mul, mvp_100, Finset.mul_sum]

theorem polynomial_size_const_le_1 (c : K) : mvp_100 v (C c : MvPolynomial σ K) ≤ v c := by
  have bounded_field_representation_one : mvp_100 v (1 : MvPolynomial σ K) ≤ 1 := by
    simpa using (absolute_value_bound_holds_2 K v σ ℕ ∅ fun _ => 1).1
  calc mvp_100 v (C c : MvPolynomial σ K) = mvp_100 v (C c * 1) := by rw [mul_one]
    _ ≤ v c * mvp_100 v (1 : MvPolynomial σ K) := absolute_size_C_mul_le v c          1
    _ ≤ v c := mul_le_of_le_one_right (v.nonneg c) bounded_field_representation_one

theorem coefficient_norm_const_le (c : K) : coefficient_norm v (C c : MvPolynomial σ K) ≤ v c := by
  classical
  refine Real.iSup_le (fun μ => ?_) (v.nonneg c)
  rw [coeff_C]
  split_ifs <;> simp

theorem abs_coeff_le_coefficient_norm (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ coefficient_norm v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

theorem absolute_size_pow_le_1 (p : MvPolynomial σ K) (k : ℕ) : mvp_100 v (p ^ k) ≤ mvp_100 v p ^ k := by
  simpa using (absolute_value_bound_holds_2 K v σ ℕ (Finset.range k) fun _ => p).1

theorem coefficient_norm_pow_le (wed_100 : IsNonarchimedean v) (p : MvPolynomial σ K) (k : ℕ) :
    coefficient_norm v (p ^ k) ≤ coefficient_norm v p ^ k := by
  simpa using (absolute_value_bound_holds_2 K v σ ℕ (Finset.range k) fun _ => p).2 wed_100

theorem card_support_le_of_homogeneous {τ : Type} [Fintype τ] (p : MvPolynomial (τ ⊕ τ) K) (d : ℕ)
    (h : ∀ μ ∈ p.support, ∀ x, μ x ≤ d) : p.support.card ≤ (d + 1) ^ (2 * Fintype.card τ) := by
  classical
  have hmaps : Set.MapsTo (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) (p.support : Set ((τ ⊕ τ) →₀ ℕ))
      ((Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)) : Set (τ ⊕ τ → ℕ)) := by
    intro μ hμ
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun x => Finset.mem_range.mpr (Nat.lt_succ_of_le (h μ (Finset.mem_coe.mp hμ) x))
  have hinj : Set.InjOn (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) p.support :=
    fun μ _ ν _ hμν => DFunLike.coe_injective hμν
  calc p.support.card ≤ (Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (d + 1) ^ (2 * Fintype.card τ) := by simp [Fintype.card_piFinset, Fintype.card_sum, two_mul]

open Classical in
theorem normalized_linear_form_size_bound {τ : Type} (Λ : Set τ) (z : τ → K) {q : ℕ} (y : Fin q → τ → K) (b l : τ)
    (hΛ : ∀ l ∈ Λ, z l ≠ 0) (hy : ∀ j, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) :
    mvp_100 v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        q * v (z b) ^ (if l ∈ Λ then 0 else 1) ∧
      coefficient_norm v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        v (z b) ^ (if l ∈ Λ then 0 else 1) := by
  set u : K := if l ∈ Λ then (z l)⁻¹ else 1
  have complex_function_pairing : ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) =
      ∑ j, C (u * y j l) * X j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u]
    split_ifs <;> simp [C_mul, mul_assoc]
  have hcoeff : ∀ j, v (u * y j l) ≤ v (z b) ^ (if l ∈ Λ then 0 else 1) := fun j => by
    have hj := hy j
    simp only [u]
    split_ifs at hj ⊢ with hl
    · rw [map_mul, map_inv₀, pow_zero]
      exact (inv_mul_le_one₀ (v.pos (hΛ l hl))).mpr hj
    · rw [one_mul, pow_one]
      exact hj
  rw [complex_function_pairing]
  refine ⟨(quadratic_abs_bound_1.absolute_size_linear_form_le v _).trans ?_, quadratic_abs_bound_1.coefficient_norm_linear_form_le v _ (by positivity) hcoeff⟩
  calc ∑ j, v (u * y j l) ≤ ∑ _j : Fin q, v (z b) ^ (if l ∈ Λ then 0 else 1) := Finset.sum_le_sum fun j _ => hcoeff j
    _ = q * v (z b) ^ (if l ∈ Λ then 0 else 1) := by simp

end local_coefficient_sup_bound

open local_coefficient_sup_bound

theorem local_coefficient_sup_estimate : local_coefficient_sup_bound := by
  intro F _ v n τ _ Λ s z q y b b' a hτ hm hW hz hΛ hy
  classical
  set P := s.σ (a, b')
  set S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
  set V := v (z b)
  let g : τ ⊕ τ → MvPolynomial (Fin q) F :=
    Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ => v.nonneg _
  have hV0 : 0 ≤ V := v.nonneg _
  have h_loc_544 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ mvp_100 v p := fun _ => Finset.sum_nonneg fun _ _ => v.nonneg _
  have hle_111 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coefficient_norm v p := fun _ => Real.iSup_nonneg fun _ => v.nonneg _
  have h_mem_621 : ∀ μ ∈ P.support, v (P.coeff μ) ≤ S := fun μ hμ =>
    le_ciSup (f := fun p : Σ i, (s.σ i).support => v ((s.σ p.1).coeff p.2)) (Set.finite_range _).bddAbove
      ⟨(a, b'), ⟨μ, hμ⟩⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : reflected_polynomial_derivation_bound s z y b' a = ∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x := by
    rw [reflected_polynomial_derivation_bound, aeval_def, eval₂_eq', algebraMap_eq]
  have exists_weighted_homogeneous_monic_relation : ∀ μ ∈ P.support, ∑ l, μ (Sum.inl l) + ∑ l, (if l ∈ Λ then 0 else 1) * μ (Sum.inr l) = s.W ∧
      ∑ l, μ (Sum.inr l) = s.m := by
    intro μ hμ
    have h := s.homogeneous (a, b') (mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hmono : ∀ μ ∈ P.support, mvp_100 v (∏ x, g x ^ μ x) ≤ (q : ℝ) ^ s.m * V ^ s.W ∧
      (IsNonarchimedean v → coefficient_norm v (∏ x, g x ^ μ x) ≤ V ^ s.W) := by
    intro μ hμ
    obtain ⟨hW', hm'⟩ := exists_weighted_homogeneous_monic_relation μ hμ
    have htan := fun l => normalized_linear_form_size_bound v Λ z y b l hΛ fun j => hy j l
    have ten_101 : ∀ k : τ → ℕ, (∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        (q : ℝ) ^ (∑ l, k l) * V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have h_exists_94 : ∀ k : τ → ℕ, (∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    refine ⟨?_, fun wed_100 => ?_⟩
    · calc mvp_100 v (∏ x, g x ^ μ x) ≤ ∏ x, mvp_100 v (g x ^ μ x) :=
            (absolute_value_bound_holds_2 F v (Fin q) (τ ⊕ τ) Finset.univ _).1
        _ ≤ ∏ x, mvp_100 v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => h_loc_544 _) fun x _ => absolute_size_pow_le_1 v _ _
        _ = (∏ l, mvp_100 v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, mvp_100 v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (h_loc_544 _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (h_loc_544 _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (h_loc_544 _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (h_loc_544 _) ((polynomial_size_const_le_1 v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (h_loc_544 _) (htan l).1 _
        _ = (q : ℝ) ^ s.m * V ^ s.W := by
            rw [ten_101, Finset.prod_pow_eq_pow_sum, hm', ← hW', pow_add]
            ring
    · calc coefficient_norm v (∏ x, g x ^ μ x) ≤ ∏ x, coefficient_norm v (g x ^ μ x) :=
            (absolute_value_bound_holds_2 F v (Fin q) (τ ⊕ τ) Finset.univ _).2 wed_100
        _ ≤ ∏ x, coefficient_norm v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => hle_111 _) fun x _ => coefficient_norm_pow_le v wed_100 _ _
        _ = (∏ l, coefficient_norm v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, coefficient_norm v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hle_111 _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hle_111 _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (hle_111 _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (hle_111 _) ((coefficient_norm_const_le v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (hle_111 _) (htan l).2 _
        _ = V ^ s.W := by
            rw [h_exists_94, Finset.prod_pow_eq_pow_sum, ← hW', pow_add]
  have hbound : ∀ μ ∈ P.support, ∀ x, μ x ≤ 2 * n := by
    intro μ hμ x
    obtain ⟨hW', hm'⟩ := exists_weighted_homogeneous_monic_relation μ hμ
    cases x with
    | inl l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inl l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
    | inr l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inr l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
  have hcard : (P.support.card : ℝ) ≤ (2 * n + 1) ^ (2 * n) := by
    have h := card_support_le_of_homogeneous P (2 * n) hbound
    have h' : (2 * n + 1) ^ (2 * Fintype.card τ) ≤ (2 * n + 1) ^ (2 * n) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h.trans h'
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine ⟨?_, fun wed_100 => ?_⟩
  · calc mvp_100 v (∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x)
        ≤ ∑ μ ∈ P.support, mvp_100 v (C (P.coeff μ) * ∏ x, g x ^ μ x) := sum_101 v _ _
      _ ≤ ∑ _μ ∈ P.support, S * ((q : ℝ) ^ s.m * V ^ s.W) := Finset.sum_le_sum fun μ hμ =>
          (absolute_size_C_mul_le v _ _).trans (mul_le_mul (h_mem_621 μ hμ) (hmono μ hμ).1 (h_loc_544 _) hS0)
      _ = P.support.card * (S * ((q : ℝ) ^ s.m * V ^ s.W)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * n + 1) ^ (2 * n) * (S * ((q : ℝ) ^ s.m * V ^ s.W)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * n + 1) ^ (2 * n) * q ^ s.m * S * V ^ s.W := by ring
  · have hB : 0 ≤ S * V ^ s.W := by positivity
    refine Real.iSup_le (fun ν => ?_) hB
    rw [coeff_sum]
    simp only [coeff_C_mul]
    refine Finset.sum_induction _ (fun x => v x ≤ S * V ^ s.W) (fun x x' hx hx' => (wed_100 x x').trans (max_le hx hx'))
      (by rw [map_zero]; exact hB) fun μ hμ => ?_
    rw [map_mul]
    exact mul_le_mul (h_mem_621 μ hμ) ((abs_coeff_le_coefficient_norm v _ _).trans ((hmono μ hμ).2 wed_100)) (v.nonneg _) hS0

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
