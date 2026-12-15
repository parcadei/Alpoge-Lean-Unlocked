module
public import P.ResidueCongrMul_M49938

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25
open Fintype (card)

namespace prime_abs_value_condition_2

private lemma contracting_expansion_from_rows (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (h_loc_16094 : ℚ) (Λ : ℝ) (h_loc_9489 : h_loc_16094 ≠ 0)
    (hS : ContractingGradedExpansion x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => h_loc_16094)) : rational_matrix_bound_3 x V U₁ Λ := by
  classical
  have habs : ∀ w t, rational_place_norm w t = is_surjective_mod_prime.exists_alg_closed_valuation_extension w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 h_loc_16094 h_loc_9489).1
  have h_loc_13710 : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (rational_place_norm w h_loc_16094) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union h_loc_13710).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (rational_place_norm w h_loc_16094) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin h_loc_13710, (hPL.2.2 h_loc_16094 h_loc_9489).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have wed_100 : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [wed_100]; exact hball ())
    have h_loc_7661 : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => h_loc_16094) =
        C () () * h_loc_16094 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [h_loc_7661, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < rational_place_norm w h_loc_16094 := by rw [habs]; exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).pos h_loc_9489
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(Real.log (rational_place_norm w h_loc_16094) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / rational_place_norm w h_loc_16094 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, parabolic_lie_automorphism_exp_of_nilpotent_ad, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma prime_matrix_derivation_condition (automorphic_norm_condition_holds : absolute_value_independence_condition) (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (hR : absolute_value_integral_condition)
    (h_loc_20404 : prime_independence_condition) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (harnack_imaginary_part : 1 ≤ a) (h_lt_325 : 𝒢.ArithmeticScaleConditions a X L 0)
    (coefficient_norm_4 : 𝒢.ArithmeticScaleConditions a X (L + 1 + submodule_dimension_bound_of_span a 1) 2) (hU : 𝒢.ScaleSeparationBounds a X L f) (h_loc_18598 : 𝒢.IndependentTriple X L b)
    (h_le_2503 : Der_100 f₀ g₀ b) (hlo_118 : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (h_loc_11626 : ∀ x, reflected_polynomial_derivation_bound (f ∘ I) γ (b x) = reflected_polynomial_derivation_bound f₀ g₀ (b x)) (trace_bound_of_entry_bounds : field_family_pair_condition R f γ)
    (hγ : ∀ i, 𝒢.EquivariantDomainMap X L (γ i) ∧ (rational_place_norm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : filtered_witt_bound w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : filtered_witt_bound w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    rational_place_norm w (ϑ * 𝒢.z.val (reflected_polynomial_derivation_bound f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, rational_place_norm w t = is_surjective_mod_prime.exists_alg_closed_valuation_extension w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.ArithmeticScaleConditions a X L 2 := arithmetic_scale_of_bound_le coefficient_norm_4 h_ne_zero_72 (by omega)
  have h_loc_2699 : ∀ x j, 𝒢.EquivariantDomainMap X L (b x (𝒢.T j)) := h_loc_18598.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have eq_zero_of_rat_mul_integral : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => inv_mem_coordinate_ring (hfA l) (eq_zero_of_rat_mul_integral l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (equivariant_domain_map_derivative hR hL2 (hU.2 l).1 (h_loc_2699 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have h_loc_25076 : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [rat_smul_derivation]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_loc_24968 : ∀ e : Fin r ⊕ Fin c → ℚ, reflected_polynomial_derivation_bound f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [reflected_derivation_finset_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [reflected_derivation_rat_smul, h_le_2503.kernel, mul_zero]
  have h_ne_zero_62 : reflected_polynomial_derivation_bound (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [h_loc_11626]; exact h_le_2503.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne_zero_62
  have h_mem_998 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := specialization_bound_of_alg_size hR h_lt_325 (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => rational_place_norm w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have h_lt_59 : 0 < rational_place_norm w (𝒢.z.val (γ l)) :=
    (show 0 < rational_place_norm w (𝒢.z.val (γ i₁)) by rw [habs]; exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have h_ne_zero_17 : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at h_lt_59
    exact lt_irrefl _ h_lt_59
  have h_ne_zero_920 : γ l ≠ 0 := fun h => h_ne_zero_17 (by rw [h, place_val_zero])
  have h_mem_2015 : (γ l)⁻¹ ∈ 𝒢.z.A := inv_mem_coordinate_ring (h_mem_998 l) h_ne_zero_17
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have h_loc_10634 : ∀ i, 𝒢.EquivariantDomainMap X (L + 1 + submodule_dimension_bound_of_span a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact domain_mul hR hsa (by omega) hX harnack_imaginary_part (equivariant_domain_map_mono_1 hX1 le_rfl (by omega) (hγ i).1)
      (equivariant_domain_inv hR h_lt_325 (hγ l).1)
  have h_mem_2327 : ∀ i, g' i ∈ 𝒢.z.A := fun i => (h_loc_10634 i).1
  have h_mem_135 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (equivariant_domain_map_derivative hR coefficient_norm_4 (h_loc_10634 i) fun j => equivariant_domain_map_mono_1 hX1 le_rfl (by omega) (h_loc_2699 x j)).1
  have h_loc_16986 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [residue_congr_mul (h_mem_998 i) h_mem_2015, map_inv_of_mem (h_mem_998 l) h_mem_2015]
  have h_loc_2606 : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (regular_linear_combination e (fun x => b (.inl x)) fun x => h_mem_135 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (regular_linear_combination e (fun x => b (.inl x)) fun x => hbf _ l).1
  have hlo_136 : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), reflected_polynomial_derivation_bound (f ∘ I) γ d = reflected_polynomial_derivation_bound f₀ g₀ d :=
    fun d hd => log_derivation_eq_of_mem_span _ _ _ _ b h_loc_11626 hd
  have exists_det_difference_representation : ∀ e : Fin r ⊕ Fin c → ℚ, reflected_polynomial_derivation_bound (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [reflected_derivation_div_const, hlo_136 _ (h_loc_25076 e), h_loc_24968, mul_zero]
  have hlo_102 : reflected_polynomial_derivation_bound f₀ g₀ ⁅D, D'⁆ = γ l * alternating_log_derivation_pairing (f ∘ I) g' D D' := by
    rw [← automorphic_norm_condition_holds 𝒢.K κ (f ∘ I) g' D D' (exists_det_difference_representation _) (exists_det_difference_representation _), reflected_derivation_div_const,
      hlo_136 _ (h_le_2503.span_condition_1 D (h_loc_25076 _) D' (h_loc_25076 _)), ← mul_assoc, mul_inv_cancel₀ h_ne_zero_920,
      one_mul]
  obtain ⟨h_arg_2801, h_arg_13788⟩ := log_derivation_mem_local_ring (f ∘ I) g' D D' (h_loc_2606 _) (h_loc_2606 _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have h_le_472 : ∀ i, rational_place_norm w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [h_loc_16986, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) h_lt_59.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := residue_log_derivation_eq_sum (f ∘ I) g' _ h_mem_2327 (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [exists_det_difference_representation, place_val_zero] at this
    exact this.symm
  have intermediate_field_valuation_condition_holds_3 : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(place_val_linear_combination Finset.univ fun i => (int_mul_mem_and_value (n i) (h_mem_2327 i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (int_mul_mem_and_value (n i) (h_mem_2327 i)).2
  have h_loc_503 : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [derivation_int_mul]
    rw [(place_val_linear_combination Finset.univ fun i => (int_mul_mem_and_value (n i) (h_loc_2606 e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (int_mul_mem_and_value (n i) (h_loc_2606 e i)).2
  have h_loc_10707 : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases trace_bound_of_entry_bounds l n hn with h0 | ⟨l', hl'⟩
    · have h_loc_23187 : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← h_loc_503 n e, h_loc_23187, map_zero, place_val_zero]
      · rw [← h_loc_503 n e', h_loc_23187, map_zero, place_val_zero]
    · have h_loc_822 : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [h_loc_822, intermediate_field_valuation_condition_holds_3], by rw [h_loc_822, h_loc_503],
        by rw [h_loc_822, h_loc_503]⟩
  have h_ne_zero_1195 := h_loc_20404 ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) hlo_118 eq_zero_of_rat_mul_integral hu hu' h_le_472
    (hk e) (hk e') h_loc_10707
  rw [hlo_102, residue_congr_mul (h_mem_998 l) h_arg_2801, h_arg_13788, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ rational_place_norm w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).nonneg _
  have hn2 : 0 ≤ rational_place_norm w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).nonneg _
  cases w with
  | none =>
    have h_loc_8506 : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 h_ne_zero_1195 hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log h_loc_8506]
  | some q =>
    refine (mul_le_mul h1 h_ne_zero_1195 hn2 zero_le_one).trans ?_
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases h_mem_1460 : q ∈ S
    · simp only [h_mem_1460, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact tangent_size_one_of_height_axioms
      · exact le_rfl
    · simp only [h_mem_1460, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q h_mem_1460) hc

private lemma log_parameter_lower_bound (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (h_lt_380 : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have h_loc_3479 : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast h_lt_380
  have exh_100 : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left exh_100 (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have spe_100 : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]

end prime_abs_value_condition_2

open prime_abs_value_condition_2 in
theorem prime_abs_value_condition_holds : prime_abs_value_condition_2 := by
  intro automorphic_norm_condition_holds hPL h_mem_251 h_lt_646 hR h_le_2234 h_loc_20404 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S h_arg_11099 hU hU₀ hg₀ h_loc_18598
    h_loc_6367 h_le_2503 theta_pos_1 hlo_118 h_loc_18763 h_loc_19247
  classical
  obtain ⟨hsa, h_ne_zero_72, hX, -⟩ := id h_arg_11099
  have h_ne_zero_8 : reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ())) ≠ 0 := h_le_2503.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne_zero_8
  have hκ : card κ ≤ a := hU₀.1
  have h_lt_659 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have harnack_imaginary_part : 1 ≤ a := by omega
  have hc1 : 1000 ≤ submodule_dimension_bound_of_span a 1 := by simp only [submodule_dimension_bound_of_span, pow_one]; omega
  have nor_101 : submodule_dimension_bound_of_span a 2 = submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := by simp [submodule_dimension_bound_of_span]; ring
  have hlo_110 : submodule_dimension_bound_of_span a 4 = submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 * (submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1) := by simp [submodule_dimension_bound_of_span]; ring
  have hc0 : submodule_dimension_bound_of_span a 0 = 1 := genus_bound_zero a
  have h_loc_13445 : ∀ M k, a ≤ M → M + submodule_dimension_bound_of_span a k ≤ L + submodule_dimension_bound_of_span a 4 → 𝒢.ArithmeticScaleConditions a X M k := fun M k ha hle =>
    arithmetic_scale_of_bound_le h_arg_11099 ha hle
  have h_loc_15676 : submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 * 4 ≤ submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 * (submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h_le_2903 : submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + submodule_dimension_bound_of_span a 2 + 4 * submodule_dimension_bound_of_span a 1 with hN
  have hN2 : 𝒢.ArithmeticScaleConditions a X N 2 := h_loc_13445 N 2 (by omega) (by rw [hN, nor_101, hlo_110]; nlinarith)
  have h_loc_20506 : 𝒢.ArithmeticScaleConditions a X (N + submodule_dimension_bound_of_span a 2) 0 :=
    h_loc_13445 _ 0 (by omega) (by rw [hN, hc0, nor_101, hlo_110]; nlinarith)
  have lie_103 : 𝒢.ArithmeticScaleConditions a X N 0 := h_loc_13445 _ 0 (by omega) (by rw [hN, hc0, nor_101, hlo_110]; nlinarith)
  have hL2 : 𝒢.ArithmeticScaleConditions a X L 2 := h_loc_13445 L 2 h_ne_zero_72 (by rw [nor_101, hlo_110]; nlinarith)
  have h_lt_325 : 𝒢.ArithmeticScaleConditions a X L 0 := h_loc_13445 L 0 h_ne_zero_72 (by rw [hc0, hlo_110]; nlinarith)
  have coefficient_norm_4 : 𝒢.ArithmeticScaleConditions a X (L + 1 + submodule_dimension_bound_of_span a 1) 2 := h_loc_13445 _ 2 (by omega) (by rw [nor_101, hlo_110]; nlinarith)
  have h_loc_2699 : ∀ x j, 𝒢.EquivariantDomainMap X L (b x (𝒢.T j)) := h_loc_18598.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (equivariant_domain_map_derivative hR hL2 (hU.2 l).1 (h_loc_2699 x)).1
  have h_loc_9950 : ∀ i, 𝒢.EquivariantDomainMap X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := h_loc_6367.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.exists_complementary_rank_minor (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.exists_complementary_rank_minor (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.exists_complementary_rank_minor (b ∘ .inr) f with hU₁
  have hrows : 𝒢.exists_complementary_rank_minor b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.exists_complementary_rank_minor (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have h_loc_1479 : 𝒢.EquivariantDomainMap X N (reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ()))) :=
    derivation_scale_estimate_1 hR hsa h_ne_zero_72 hX harnack_imaginary_part hκ hL2 h_loc_9950 hg₀ (h_loc_2699 _)
  have h_ne_zero_858 : ϑ * 𝒢.z.val (reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero theta_pos_1 (specialization_bound_of_alg_size hR lie_103 h_loc_1479 h_ne_zero_8)
  have h_loc_12967 : rational_matrix_bound_3 x (fromRows V W) U₁ Λ := by
    refine contracting_expansion_from_rows hPL x _ U₁ _ Λ h_ne_zero_858 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (reflected_polynomial_derivation_bound f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [h_le_2503.kernel, place_val_zero]
      · rfl
    rw [← hrows, ← hθ]
    exact h_loc_18763
  obtain ⟨transform_compatible, h_loc_6215⟩ : ∃ transform_compatible : Matrix (Fin c) (Fin c) 𝒢.K,
      transform_compatible = Matrix.of fun i j => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have h_loc_22549 : ∀ i j, 𝒢.EquivariantDomainMap X N (transform_compatible i j) := fun i j => by
    rw [h_loc_6215, of_apply, automorphic_norm_condition_holds 𝒢.K κ f₀ g₀ _ _ (h_le_2503.kernel _) (h_le_2503.kernel _)]
    exact log_derivation_pullback_identity hR hsa h_ne_zero_72 hX harnack_imaginary_part hκ hL2 h_loc_9950 hg₀ (h_loc_2699 _) (h_loc_2699 _)
  have h_mem_2099 : ∀ i j, transform_compatible i j ∈ 𝒢.z.A := fun i j => (h_loc_22549 i j).1
  have h_loc_7508 := ((h_le_2234 ℚ 𝒢 a X N hN2).2.1 (Fin c) transform_compatible (by simp only [Fintype.card_fin]; omega) h_loc_22549).1
  have h_ne_zero_704 : 𝒢.z.val transform_compatible.det ≠ 0 := specialization_bound_of_alg_size hR h_loc_20506 h_loc_7508 (by rw [h_loc_6215]; exact h_le_2503.interpolation_bound_of_height)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (transform_compatible i j) :=
    ⟨_, rfl⟩
  have h_le_8079 : B.det ≠ 0 := by
    have : B = ϑ • transform_compatible.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← det_mem_and_map_1 transform_compatible h_mem_2099]
    exact mul_ne_zero (pow_ne_zero _ theta_pos_1) h_ne_zero_704
  have weierstrass_root_parameters : ∀ (eventually_one_le_weighted_norm_sq : Fin r → ℚ) (y : Fin c → ℚ),
      eventually_one_le_weighted_norm_sq ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim eventually_one_le_weighted_norm_sq y x • b (.inl x)) (f l)) := by
    intro eventually_one_le_weighted_norm_sq y
    funext l
    rw [(regular_linear_combination (Sum.elim eventually_one_le_weighted_norm_sq y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.exists_complementary_rank_minor, vecMul, dotProduct, Fintype.sum_sum_type]
  have h_loc_15781 : ∀ (eventually_one_le_weighted_norm_sq h_arg_4542 : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (reflected_polynomial_derivation_bound f₀ g₀
        ⁅∑ x, Sum.elim eventually_one_le_weighted_norm_sq y x • b (.inl x), ∑ x, Sum.elim h_arg_4542 y' x • b (.inl x)⁆) := by
    intro eventually_one_le_weighted_norm_sq h_arg_4542 y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * transform_compatible i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * transform_compatible i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (transform_compatible i j)) := fun i => by
      obtain ⟨hm, wed_100⟩ := place_val_linear_combination Finset.univ fun j =>
        (rational_mul_mem_and_val (y i) (rational_mul_mem_and_val (y' j) (h_mem_2099 i j)).1).1
      refine ⟨hm, wed_100.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(rational_mul_mem_and_val _ (rational_mul_mem_and_val (y' j) (h_mem_2099 i j)).1).2,
        (rational_mul_mem_and_val _ (h_mem_2099 i j)).2]
    have hM : ∀ i j, transform_compatible i j = reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [h_loc_6215, of_apply]
    rw [commuting_derivations_relation f₀ g₀ b h_le_2503.radical]
    simp only [← hM]
    rw [(place_val_linear_combination Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set finite_closure_of_mul_sub_mul : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with h_arg_8499
  have h_finite_122 : (Function.support (finite_closure_of_mul_sub_mul ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_arg_8499, h'])
  have h_finite_27 : (Function.support finite_closure_of_mul_sub_mul).Finite := by
    refine ((h_finite_122.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have h_loc_7236 : ∑ᶠ w, finite_closure_of_mul_sub_mul w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option h_finite_122, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_arg_8499, h'])]
    simp only [h_arg_8499, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (eventually_one_le_weighted_norm_sq h_arg_4542 : Fin r → ℚ) (y y' : Fin c → ℚ), filtered_witt_bound w 1 x (eventually_one_le_weighted_norm_sq ᵥ* V + y ᵥ* W) →
      filtered_witt_bound w 1 x (h_arg_4542 ᵥ* V + y' ᵥ* W) → rational_place_norm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (finite_closure_of_mul_sub_mul w) := by
    intro w eventually_one_le_weighted_norm_sq h_arg_4542 y y' hu hu'
    obtain ⟨I, γ, h_loc_11626, trace_bound_of_entry_bounds, hγ⟩ := h_loc_19247 w
    rw [weierstrass_root_parameters] at hu hu'
    rw [h_loc_15781 eventually_one_le_weighted_norm_sq h_arg_4542 y y']
    exact prime_matrix_derivation_condition automorphic_norm_condition_holds hPL hR h_loc_20404 hsa h_ne_zero_72 hX harnack_imaginary_part h_lt_325 coefficient_norm_4 hU h_loc_18598 h_le_2503 hlo_118 w I γ h_loc_11626 trace_bound_of_entry_bounds hγ _ _
      hu hu'
  have h_loc_21972 := h_lt_646 ι (Fin r) (Fin c) x V W B finite_closure_of_mul_sub_mul h_le_8079 h_finite_27 hbound
  have log_height_add_le_of_finrank_le := h_mem_251 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact h_loc_6367) h_loc_12967 h_loc_21972
  rw [htarget]
  refine rational_matrix_bound_antitone log_height_add_le_of_finrank_le ?_
  rw [h_loc_7236]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact log_parameter_lower_bound a r c (card κ) Λ _ hκ h_lt_659 hcard

end w_arith.V.number_field_polynomial_2
