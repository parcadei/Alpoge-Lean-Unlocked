import P.ExistsSIntegerToValuationSubring_M63483
import P.VanishingOfOppositeLinearForms_M23309
import P.VojtaConjectureHolds_M69347

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht logarithmicRadical_1)

theorem lt_polynomial_complexity_bound (d n L : ℕ) : L < adjusted_degree_complexity_bound d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem le_iterate_complexity (d n : ℕ) : ∀ s L, L ≤ (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lt_polynomial_complexity_bound d n L; omega : L ≤ adjusted_degree_complexity_bound d n L + d + 3).trans (le_iterate_complexity d n s _)

theorem pow_double_exp_add_le_double_exp (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem polynomial_size_bounds_mono_1 {σ : Type} {r g g' : ℕ} {𝓛 : PointedFieldExtension σ r} (hg : g ≤ g') (h : 𝓛.Pol_100 g) : 𝓛.Pol_100 g' :=
  ⟨h.1.trans hg, fun i => effective_form_bound_mono hg (h.2.1 i), fun i => effective_form_bound_mono hg (h.2.2 i)⟩

def standard_pointed_extension (d : ℕ) : PointedFieldExtension (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem standard_extension_size_bounds (d g : ℕ) : (standard_pointed_extension d).Pol_100 g :=
  ⟨by
    have : IsEmpty (standard_pointed_extension d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [standard_pointed_extension], by simp [standard_pointed_extension]⟩, fun i => i.elim0⟩

theorem standard_extension_coordinate_relations {k : Type} [Field k] (d : ℕ) (c : (standard_pointed_extension d).γ → k) (a : Fin d → k) :
    coordinate_polynomial_relations (standard_pointed_extension d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ wed_100 _ => funext fun l => wed_100 l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem standard_extension_height_eq_one {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (standard_pointed_extension d).γ → k) : height_1 c = 1 := by
  have : IsEmpty (standard_pointed_extension d).γ := (inferInstance : IsEmpty Empty)
  simp [height_1]

theorem ht_nonneg_4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem twice_le_scaled_power (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem height_bound_of_scaled_inequality_1 {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (blo_104 : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have adjoint_relation_of_local_coordinates : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have padic_field_derivation : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ padic_field_derivation]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) adjoint_relation_of_local_coordinates
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem polynomial_relation_of_witt_and_dedekind : number_field_height_bound_condition := by
  intro hL hN int_109 hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have bilinear_matrix_update : ∀ B : ℕ, 1 ≤ number_field_bound B k := fun B => ((hL k).2 B).1
  have even_height_inequalities_mono_1 : ∀ B B' : ℕ, B ≤ B' → number_field_bound B k ≤ number_field_bound B' k := fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := ht_nonneg_4 x₀
  have pol_105 : 0 ≤ logarithmicRadical_1 x₀ + log_discriminant F := add_nonneg (logarithmic_radical_nonneg x₀) (log_discriminant_nonneg_3 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x₀ + log_discriminant F) := mul_nonneg (by positivity) pol_105
  have S0 : 0 ≤ (polynomial_degree_bound_two_params d n : ℝ) * number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [bilinear_matrix_update (polynomial_size_bound_of_degree_and_dimension d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x₀ + log_discriminant F) +
      polynomial_degree_bound_two_params d n * number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k < ht x₀ := by
    simp only [number_field_bound, log_discriminant]; linarith
  have hX : ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (logarithmicRadical_1 x₀ + log_discriminant F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [exists_large_parameter_threshold, div_le_iff₀ (by positivity)]
    linarith
  have exists_residue_derivation_bounds : ∀ (s L : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.Pol_100 (2 ^ 2 ^ L) → coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) →
      2 ^ 2 ^ (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] L ≤ polynomial_size_bound_of_degree_and_dimension d n →
      (exists_s_integer_to_valuation_subring d n s L : ℝ) * (height_1 c + number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ log_height_le_of_size_bound hst _ blo_104
      have z := int_109 d k d (2 ^ 2 ^ L) 𝓛 c (projective_coefficient_polynomial k d x₀) le_rfl log_height_le_of_size_bound hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ height_1 c := by
        unfold height_1; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_4 (c i); linarith
      have : (hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L) : ℝ) * height_1 c ≤
          (exists_s_integer_to_valuation_subring d n 0 L : ℝ) * (height_1 c + number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k) := by
        rw [exists_s_integer_to_valuation_subring]; exact mul_le_mul_of_nonneg_left (by linarith [bilinear_matrix_update (polynomial_size_bound_of_degree_and_dimension d n)]) (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL log_height_le_of_size_bound hst hE blo_104
      have hl := lt_polynomial_complexity_bound d n L
      have exists_strip_exp_power : (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s + 1] L =
          (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] (adjusted_degree_complexity_bound d n L + d + 3) := Function.iterate_succ_apply _ s L
      have h_le_7325 : 2 ^ 2 ^ adjusted_degree_complexity_bound d n L ≤ polynomial_size_bound_of_degree_and_dimension d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := le_iterate_complexity d n s (adjusted_degree_complexity_bound d n L + d + 3)
        rw [exists_strip_exp_power]; omega
      have hc0 : 0 ≤ height_1 c := by
        unfold height_1; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_4 (c i); linarith
      have exists_preimage_of_mem_degree_zero : 0 ≤ height_1 c + number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k := by linarith [bilinear_matrix_update (polynomial_size_bound_of_degree_and_dimension d n)]
      rw [exists_s_integer_to_valuation_subring] at blo_104
      have complex_sequence_estimate : (((2 * (2 ^ 2 ^ adjusted_degree_complexity_bound d n L + 1) ^ d * exists_s_integer_to_valuation_subring d n s (adjusted_degree_complexity_bound d n L + d + 3) + 2) ^
          2 ^ 2 ^ adjusted_degree_complexity_bound d n L : ℕ) : ℝ) * (height_1 c + number_field_bound (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) k) ≤ ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [even_height_inequalities_mono_1 _ _ h_le_7325]) (Nat.cast_nonneg _)) blo_104
      have rel := hS k F d n L (2 * (2 ^ 2 ^ adjusted_degree_complexity_bound d n L + 1) ^ d * exists_s_integer_to_valuation_subring d n s (adjusted_degree_complexity_bound d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 log_height_le_of_size_bound hst (by omega) hL hX complex_sequence_estimate
      have h_le_2217 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨h_loc_4366, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) 𝓛 c (projective_coefficient_polynomial k d x₀) _
        (polynomial_size_bounds_mono_1 h_le_2217 log_height_le_of_size_bound) hst rel
      have adjoint_translation_formula := twice_le_scaled_power (exists_s_integer_to_valuation_subring d n s (adjusted_degree_complexity_bound d n L + d + 3)) (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((exists_s_integer_to_valuation_subring d n s (adjusted_degree_complexity_bound d n L + d + 3) : ℝ) * (height_1 c + number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ exists_preimage_of_mem_degree_zero) blo_104
        exact_mod_cast adjoint_translation_formula
      refine ih (adjusted_degree_complexity_bound d n L + d + 3) h_loc_4366 c' (by omega) (by omega)
        (polynomial_size_bounds_mono_1 (pow_double_exp_add_le_double_exp _ _) sz') st' (exists_strip_exp_power ▸ hE) (height_bound_of_scaled_inequality_1 H0 hh' hJ2)
  refine exists_residue_derivation_bounds d (d + n + 2) (standard_pointed_extension d) (fun i => Empty.elim i) rfl le_rfl (standard_extension_size_bounds _ _) (standard_extension_coordinate_relations _ _ _)
    le_rfl ?_
  rw [standard_extension_height_eq_one]
  have hF : (polynomial_degree_bound_two_params d n : ℝ) = 2 * exists_s_integer_to_valuation_subring d n d (d + n + 2) := by rw [polynomial_degree_bound_two_params]; push_cast; ring
  have pair_eq_code_of_equality : (0 : ℝ) ≤ exists_s_integer_to_valuation_subring d n d (d + n + 2) := Nat.cast_nonneg _
  have := bilinear_matrix_update (polynomial_size_bound_of_degree_and_dimension d n)
  calc (exists_s_integer_to_valuation_subring d n d (d + n + 2) : ℝ) * (1 + number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k)
      ≤ exists_s_integer_to_valuation_subring d n d (d + n + 2) * (2 * number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k) := mul_le_mul_of_nonneg_left (by linarith) pair_eq_code_of_equality
    _ = polynomial_degree_bound_two_params d n * number_field_bound (polynomial_size_bound_of_degree_and_dimension d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end w_arith.RelativeForm_1
