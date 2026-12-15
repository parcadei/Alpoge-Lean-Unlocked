import P.MeasureIndexPos_M05799
import P.NormalizedWeightCoordinates_M39948
import P.EvenHeightInequalities_M73985

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.SmoothMap
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric

theorem valuation_bound_polynomial_eval {a T : ℝ} {j : ℕ} (a0 : 0 ≤ a) (h : a ≤ T.exp) (l : j ≤ T) : a ^ j ≤ (T ^ 2).exp := by
  refine (pow_le_pow_left₀ a0 h j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  exact mul_le_mul_of_nonneg_right l ((Nat.cast_nonneg j).trans l)

theorem sum_sq_norm_inner_matrix_mul_vec_eq {R n c P : ℕ} {A A₁ : ℝ} (r : 8192 ≤ R) (l : n ≤ R) (l' : c ≤ R) (component_mul_projection_apply : P = (c + 1) * n)
    (eA : A = 2 ^ n * (4 * c * 4 ^ c + 1) ^ n) (h_loc_13614 : A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial) :
    (1 + 2 * (A * A₁)) * Real.exp c ≤ PolynomialMethods.weighted_residue_bound.X 2 R ∧ ((4 * (P + 1) + 2 : ℕ) : ℝ) ≤ PolynomialMethods.weighted_residue_bound.X 2 R := by
  have r' : (8192 : ℝ) ≤ R := by exact_mod_cast r
  have n1 : (n : ℝ) ≤ R := Nat.cast_le.2 l
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 l'
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * R ^ 2 := ⟨_, rfl⟩
  have t1 : 16 * (R : ℝ) ≤ T := by nlinarith
  have m1 : ((P + 1 : ℕ) : ℝ) ≤ T := by
    rw [component_mul_projection_apply]; push_cast; nlinarith [mul_le_mul c1 n1 n0 (c0.trans c1)]
  have ex : ∀ {a T : ℝ}, a ≤ T → a ≤ T.exp := fun {a T} h => by linarith [Real.add_one_le_exp T]
  have t2 : T ≤ T ^ 2 := by nlinarith
  have matrix_submodule_bound_combined : 7 * T ^ 2 ≤ Real.exp R := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp R (by linarith) 5)
    rw [hT, le_div_iff₀ (by positivity), show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
    nlinarith [mul_le_mul_of_nonneg_right r' (show 0 ≤ (R : ℝ) ^ 4 by positivity), show 0 ≤ (R : ℝ) ^ 4 by positivity]
  refine ⟨?_, ex (le_trans (by push_cast at m1 ⊢; linarith) matrix_submodule_bound_combined)⟩
  have u1 := valuation_bound_polynomial_eval (a := 2) (j := n) (T := T) (by norm_num) (ex (by linarith)) (by linarith)
  have mem_subfield_of_algebraic_sequence := valuation_bound_polynomial_eval (a := 4 * c * 4 ^ c + 1) (j := n) (T := T) (by positivity) (by
    have a : (4 : ℝ) ^ c ≤ Real.exp (c * 4) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (ex le_rfl) c
    have d : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 * (c : ℝ) + 1) * 4 ^ c := by rw [add_mul, one_mul]; linarith
      _ ≤ Real.exp (4 * c) * Real.exp (c * 4) :=
        mul_le_mul (Real.add_one_le_exp _) a (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith) (by linarith)
  have triple_sub_one_mul_eq_zero := valuation_bound_polynomial_eval (a := 3) (j := P) (T := T) (by norm_num) (ex (by linarith)) (by push_cast at m1; linarith)
  have u4 := valuation_bound_polynomial_eval (a := 8 * c) (j := P + 1) (T := T) (by positivity) (ex (by linarith)) m1
  have h_loc_20248 : ((P + 1).factorial : ℝ) ≤ (T ^ 2).exp := le_trans (by exact_mod_cast Nat.factorial_le_pow (P + 1))
    (valuation_bound_polynomial_eval (a := (P + 1 : ℕ)) (j := P + 1) (by positivity) (ex m1) m1)
  have h_loc_7277 : Real.exp c ≤ (T ^ 2).exp := Real.exp_le_exp.2 (by linarith)
  have h_le_7867 : 3 ≤ (T ^ 2).exp := ex (by linarith)
  have h_loc_9025 : (T ^ 2).exp ^ 7 ≤ PolynomialMethods.weighted_residue_bound.X 2 R := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by exact_mod_cast matrix_submodule_bound_combined)
  generalize (T ^ 2).exp = U at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 h_loc_20248 h_loc_7277 h_le_7867 h_loc_9025
  have u0 : 0 ≤ U := by linarith
  have h_le_8648 : 1 ≤ U ^ 5 := one_le_pow₀ (by linarith)
  calc _ ≤ (U ^ 5 + 2 * (U * U * (U * U * U))) * U := by rw [eA, h_loc_13614]; gcongr
    _ = 3 * U ^ 6 := by ring
    _ ≤ U * U ^ 6 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact h_loc_9025

theorem exists_uniform_power_majorant (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial ∧
    ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, rfl, fun k hk X hX => ?_⟩
  set N := k / 2
  have h_loc_4948 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_loc_23798 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := factorial_term_le_one_add_pow N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have par_101 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_loc_15795 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have par_101 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have hlo_102 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_loc_24255 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have hei_109 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_loc_24386 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

section
variable (D : IsHypersurfacePresentation)
def measure_parameter_type : Type := {c : ℕ // 0 < c ∧ PolynomialMethods.weighted_residue_bound.NilpotentPeriodMap c D}
def measure_index_2 (finite_fiber_closure_1 : measure_parameter_type D) : ℕ := finite_fiber_closure_1.1

theorem measure_index_pos (finite_fiber_closure_1 : measure_parameter_type D) : 0 < measure_index_2 D finite_fiber_closure_1 := finite_fiber_closure_1.2.1

theorem adjoint_pairing_pos (finite_fiber_closure_1 : measure_parameter_type D) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < lie_representation_of_adjoint_generation D x y :=
  (finite_fiber_closure_1.2.2 x hx y hy).1

theorem pairing_mul_scaled_dist_le_one (finite_fiber_closure_1 : measure_parameter_type D) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / measure_index_2 D finite_fiber_closure_1) ≤ 1 :=
  (finite_fiber_closure_1.2.2 x hx y hy).2.1

theorem one_le_pairing_mul_dist_pow (finite_fiber_closure_1 : measure_parameter_type D) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ measure_index_2 D finite_fiber_closure_1 :=
  (finite_fiber_closure_1.2.2 x hx y hy).2.2.1

theorem quadratic_form_comparison_1 (finite_fiber_closure_1 : measure_parameter_type D) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) :
    quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ measure_index_2 D finite_fiber_closure_1 * quadratic_forms_eq_sum_embeddings D y v :=
  (finite_fiber_closure_1.2.2 x hx y hy).2.2.2.1 v

theorem measure_lie_word_sublevel_le {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) (h_loc_5254 : zilber_pink_height_conjecture) (h_loc_7162 : prime_power_residue_ring) (finite_fiber_closure_1 : measure_parameter_type D) (h_arg_10455 : differential_measure_condition)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | lie_word_norm D g ≤ s} ≤ (⌊(2 * √s / √(r / (measure_index_2 D finite_fiber_closure_1 * 2 ^ measure_index_2 D finite_fiber_closure_1 *
      (1 + √s) ^ measure_index_2 D finite_fiber_closure_1)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | lie_word_norm D g ≤ r} := by
  set c := measure_index_2 D finite_fiber_closure_1 with h_arg_12545
  have hc : 0 < c := measure_index_pos D finite_fiber_closure_1
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_arg_13908
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.exists_exponential_summability D.y₀).PosDef := D.mem.2
  have hy0 := basepoint_mem_domain D
  have hnq := quadratic_forms_eq_sum_embeddings_nonneg D D.mem
  have h_loc_20440 : ∀ v, quadratic_forms_eq_sum_embeddings D D.y₀ (-v) = quadratic_forms_eq_sum_embeddings D D.y₀ v := by intro v; simp [quadratic_forms_eq_sum_embeddings, Matrix.mulVec_neg]
  let O : Set (complex_coordinate_condition D.n ℝ) := {x | (∃ h ∈ BoundedCentralizerWitness D, x = h *ᵥ D.y₀) ∧ quadratic_forms_eq_sum_embeddings D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (complex_coordinate_condition D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ quadratic_forms_eq_sum_embeddings D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := h_arg_10455 D.n ((δ ^ 2)⁻¹ • D.exists_exponential_summability D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v wed_100
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 wed_100
      refine ⟨?_, ?_⟩
      · have h1 : quadratic_forms_eq_sum_embeddings D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have eva_108 : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem eva_108 hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have h_loc_19040 : ∀ x ∈ O, ∃ x' ∈ F, quadratic_forms_eq_sum_embeddings D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [quadratic_forms_eq_sum_embeddings] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' eva_108
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) eva_108
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_loc_20440, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' eva_108
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_loc_577 : ∀ x' ∈ F, ∃ h ∈ BoundedCentralizerWitness D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_le_6588 hhx using h_loc_577
  have hsub : {g : Mie_100 D.n | lie_word_norm D g ≤ s} ⊆ (BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_le_7478 : g ∈ (BoundedCentralizerWitness D : Set (Mie_100 D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_arg_1444
      have h_loc_13692 : x ∈ O := ⟨⟨of g, h_le_7478, rfl⟩, hg⟩
      obtain ⟨x', h_loc_22620, hlt⟩ := h_loc_19040 x h_loc_13692
      refine Set.mem_iUnion₂.2 ⟨x', h_loc_22620, ?_⟩
      set h := hh x' with h_arg_10915
      have h_mem_2203 : h ∈ BoundedCentralizerWitness D := h_le_6588 x' h_loc_22620
      have h_loc_954 : x' = h *ᵥ D.y₀ := hhx x' h_loc_22620
      have h_loc_25083 := finite_family_of_centralizer D h_mem_2203
      have h_mem_1928 : h⁻¹ ∈ BoundedCentralizerWitness D := ((h_loc_7162 D).2.2.1 h h_mem_2203).2.1
      have h_loc_22343 := finite_family_of_centralizer D h_mem_1928
      have h_loc_23044 : x ∈ D.X := (finite_family_of_centralizer D h_le_7478).2 D.y₀ hy0
      have hpX : x' ∈ D.X := h_loc_954 ▸ h_loc_25083.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_loc_22343.2 x h_loc_23044
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [h_loc_954, mulVec_mulVec, nonsing_inv_mul _ h_loc_25083.1.1, one_mulVec]
      show deriv_div_sub_of_eigenvectors D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have h_cont_63 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [h_cont_63]
      have ha : deriv_div_sub_of_eigenvectors D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := quadratic_form_comparison_1 D finite_fiber_closure_1 hpX hy0 (x - x')
        have hs' : deriv_div_sub_of_eigenvectors D D.y₀ x' ≤ s := (hF.1 h_loc_22620).2
        calc deriv_div_sub_of_eigenvectors D x' x = quadratic_forms_eq_sum_embeddings D x' (x - x') := rfl
          _ ≤ (1 + √(deriv_div_sub_of_eigenvectors D D.y₀ x')) ^ c * quadratic_forms_eq_sum_embeddings D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have polynomial_height_condition_holds_8 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have exc_101 : 0 ≤ deriv_div_sub_of_eigenvectors D x' x := quadratic_forms_eq_sum_embeddings_nonneg D (mem_integral_system_of_mem_domain D hpX) _
      have mem_base_of_mem_dvr_localizations : deriv_div_sub_of_eigenvectors D x' x ≤ r / (c * 2 ^ c) := ha.trans polynomial_height_condition_holds_8.le
      have nor_101 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have h_loc_21032 : deriv_div_sub_of_eigenvectors D x' x ≤ 1 := mem_base_of_mem_dvr_localizations.trans ((div_le_one (by linarith)).2 (hr1.trans nor_101))
      have hb1 := pairing_mul_scaled_dist_le_one D finite_fiber_closure_1 hix hy0
      rw [← hip, adjoint_pairing_invariant D h_loc_5254 (SeparatingCoordinateFamily.exists_exponential_counting_parameters h_loc_5254) h_loc_22343 h_loc_23044 hpX] at hb1
      rw [hip] at hb1
      have hb2 := one_le_pairing_mul_dist_pow D finite_fiber_closure_1 h_loc_23044 hpX
      have analytic_polynomial_condition_of_special_linear := adjoint_pairing_pos D finite_fiber_closure_1 h_loc_23044 hpX
      have hle : 1 + deriv_div_sub_of_eigenvectors D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + deriv_div_sub_of_eigenvectors D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) analytic_polynomial_condition_of_special_linear
      have hbe := one_add_pow_le_linear c exc_101 h_loc_21032
      have h_lt_1297 : (2 : ℝ) ^ c * deriv_div_sub_of_eigenvectors D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * deriv_div_sub_of_eigenvectors D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : deriv_div_sub_of_eigenvectors D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_le_7478
  have hqm : Measurable (lie_word_norm D) := (continuous_lie_word_norm D).measurable
  have hU : ∀ x' ∈ F, ν {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | lie_word_norm D g ≤ r} := by
    intro x' hx'
    have hinv := ((h_loc_7162 D).2.2.1 _ (h_le_6588 x' hx')).2.1
    have hm : @Measure.map (Mie_100 D.n) (Mie_100 D.n) _ _ (fun g : Mie_100 D.n => ((hh x')⁻¹ * of g : transform_compatible D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (Mie_100 D.n) (Mie_100 D.n) _ _ fun g : Mie_100 D.n => ((hh x')⁻¹ * of g : transform_compatible D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := Mie_100 D.n))).measurable
    have weight_le : MeasurableSet {g : Mie_100 D.n | lie_word_norm D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (Mie_100 D.n) (Mie_100 D.n) _ _ (fun g : Mie_100 D.n => ((hh x')⁻¹ * of g : transform_compatible D.n ℝ)) ν)
          {g | lie_word_norm D g ≤ r} := (Measure.map_apply hL weight_le).symm
      _ = ν {g | lie_word_norm D g ≤ r} := by rw [hm]
  have hne_106 : ν (BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ = 0 := hH.1
  calc ν {g | lie_word_norm D g ≤ s}
      ≤ ν ((BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ + ν (⋃ x' ∈ F, {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq hne_106) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | lie_word_norm D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | lie_word_norm D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

theorem exists_polynomial_sublevel_bound {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) (h_loc_5254 : zilber_pink_height_conjecture) (h_loc_7162 : prime_power_residue_ring) (finite_fiber_closure_1 : measure_parameter_type D) (h_arg_10455 : differential_measure_condition) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, (A = 2 ^ D.n * (4 * measure_index_2 D finite_fiber_closure_1 * 4 ^ measure_index_2 D finite_fiber_closure_1 + 1) ^ D.n ∧
      P = (measure_index_2 D finite_fiber_closure_1 + 1) * D.n) ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | lie_word_norm D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | lie_word_norm D g ≤ 1 / k} := by
  set c := measure_index_2 D finite_fiber_closure_1
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast measure_index_pos D finite_fiber_closure_1
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, ⟨rfl, rfl⟩, fun k hk s hs => ?_⟩
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_loc_23798
  refine (measure_lie_word_sublevel_le D hH h_loc_5254 h_loc_7162 finite_fiber_closure_1 h_arg_10455 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with int_109
  have h_diff : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [int_109, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have h_le_5319 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have galois_compatibility_of_surjective_hom : 0 ≤ k * s := by positivity
  have h_le_8397 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have map_zeta_ratio : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem orbit_pairing_bounds (finite_fiber_closure_1 : measure_parameter_type D) {g : Mie_100 D.n} (hg : g ∈ (BoundedCentralizerWitness D : Set (Mie_100 D.n))) :
    0 < sum_100 D (of g *ᵥ D.y₀) ∧ sum_100 D (of g *ᵥ D.y₀) * (1 + lie_word_norm D g / measure_index_2 D finite_fiber_closure_1) ≤ 1 ∧
      1 ≤ sum_100 D (of g *ᵥ D.y₀) * (1 + lie_word_norm D g) ^ measure_index_2 D finite_fiber_closure_1 ∧ 0 ≤ lie_word_norm D g := by
  have hy0 := basepoint_mem_domain D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (finite_family_of_centralizer D hg).2 D.y₀ hy0
  have hr := adjoint_generation_at_basepoint D (mem_integral_system_of_mem_domain D hx)
  refine ⟨?_, ?_, ?_, quadratic_forms_eq_sum_embeddings_nonneg D D.mem _⟩
  · rw [← hr]; exact adjoint_pairing_pos D finite_fiber_closure_1 hx hy0
  · rw [← hr]; exact pairing_mul_scaled_dist_le_one D finite_fiber_closure_1 hx hy0
  · rw [← hr]; exact one_le_pairing_mul_dist_pow D finite_fiber_closure_1 hx hy0

theorem exists_polynomial_ball_bound {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) (finite_fiber_closure_1 : measure_parameter_type D) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (h_le_7551 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | lie_word_norm D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | lie_word_norm D g ≤ 1 / k})
    (hlo_102 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (measure_index_2 D finite_fiber_closure_1 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * lie_word_norm D g}, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | lie_word_norm D g ≤ 1 / k} := by
  set c := measure_index_2 D finite_fiber_closure_1
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast measure_index_pos D finite_fiber_closure_1
  have val_151 : 1 ≤ k := by omega
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_lt_505 : 0 < ρ := by positivity
  have hqm : Measurable (lie_word_norm D) := (continuous_lie_word_norm D).measurable
  set S : ℕ → Set (Mie_100 D.n) := fun j => {g | ρ * 2 ^ j ≤ lie_word_norm D g ∧ lie_word_norm D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | lie_word_norm D g ≤ 1 / k}
  have hsub : {g : Mie_100 D.n | R ≤ k * lie_word_norm D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_loc_4894 : ρ ≤ lie_word_norm D g := by
      rw [hρ, div_le_iff₀ matrix_comparison_of_local_data, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (lie_word_norm D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, lie_word_norm D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_lt_505] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_loc_4894
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := ae_mem_bounded_centralizer D hH
  have h_loc_5629 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_loc_24386 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have h_monic_44 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have h_loc_22687 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem h_loc_22687, ae_restrict_of_ae hG] with g h_le_396 h_le_7478
      obtain ⟨h0, h1, -, tan_101⟩ := orbit_pairing_bounds D finite_fiber_closure_1 h_le_7478
      refine ENNReal.ofReal_le_ofReal ?_
      have tangent_size_one_of_height_axioms : 1 ≤ 1 + lie_word_norm D g / c := le_add_of_nonneg_right (by positivity)
      have h_le_3549 : sum_100 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : sum_100 D (of g *ᵥ D.y₀) ≤ (1 + lie_word_norm D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(sum_100 D (of g *ᵥ D.y₀) ^ k) ≤ sum_100 D (of g *ᵥ D.y₀) ^ (k / 2) := sqrt_pow_le_pow_half h0.le h_le_3549 k
        _ ≤ ((1 + lie_word_norm D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + lie_word_norm D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_le_396.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | lie_word_norm D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact h_le_7551 k val_151 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have h_le_511 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [h_le_511]
          have hk' := hlo_102 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, h_monic_44]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_loc_24468 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * lie_word_norm D g}, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum h_loc_5629
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_loc_24468]
end

theorem local_bound_matrix_image (h_loc_5254 : zilber_pink_height_conjecture) (h_loc_7162 : prime_power_residue_ring) (h_arg_10455 : differential_measure_condition) : PolynomialMethods.weighted_residue_bound.field_integral_degree_bound_condition := by
  intro D ν R₀ hH ⟨tendsto_inv_pow_at_top_zero, r1, c₀, r2, _, _, c1, c2⟩ k hk'
  obtain ⟨finite_fiber_closure_1, add_le_mul_add_div⟩ : ∃ h : measure_parameter_type D, measure_index_2 D h ≤ R₀ := ⟨⟨c₀, c1, (c2 D le_rfl).1⟩, r2⟩
  obtain ⟨A, hA, P, ⟨eA, component_mul_projection_apply⟩, h_le_7551⟩ := exists_polynomial_sublevel_bound D hH h_loc_5254 h_loc_7162 finite_fiber_closure_1 h_arg_10455
  obtain ⟨A₁, hA₁, h_loc_13614, hlo_102⟩ := exists_uniform_power_majorant (measure_index_2 D finite_fiber_closure_1) P (measure_index_pos D finite_fiber_closure_1)
  obtain ⟨evr_100, blm_100⟩ := sum_sq_norm_inner_matrix_mul_vec_eq tendsto_inv_pow_at_top_zero r1 add_le_mul_add_div component_mul_projection_apply eA h_loc_13614
  have hk : 4 * (P + 1) + 2 ≤ k := by exact_mod_cast blm_100.trans hk'
  clear eA component_mul_projection_apply h_loc_13614 blm_100 hk'
  generalize PolynomialMethods.weighted_residue_bound.X 2 (R₀ : ℝ) = Y at evr_100 ⊢
  set c := measure_index_2 D finite_fiber_closure_1 with h_arg_12545
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast measure_index_pos D finite_fiber_closure_1
  set E := Real.exp c with hE
  have h_loc_1940 : 0 < E := Real.exp_pos _
  dsimp only
  have val_151 : 1 ≤ k := by omega
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  set m := ν {g | lie_word_norm D g ≤ 1 / k} with h_arg_5314
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := ae_mem_bounded_centralizer D hH
  have hqm : Measurable (lie_word_norm D) := (continuous_lie_word_norm D).measurable
  have hcont : Continuous fun g : Mie_100 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := Mie_100 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : Mie_100 D.n => sum_100 D (of g *ᵥ D.y₀) := (measurable_inner_product_bound D).comp hcont.measurable
  have h_lt_729 : Measurable fun g : Mie_100 D.n => sum_100 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have eval2_smul_of_is_homogeneous : Measurable fun g : Mie_100 D.n => √(sum_100 D (of g *ᵥ D.y₀) ^ k) := h_lt_729.sqrt
  have h_le_7055 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᵐ g ∂ν, 0 ≤ sum_100 D (of g *ᵥ D.y₀) ^ k ∧
      sum_100 D (of g *ᵥ D.y₀) ^ k ≤ √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∧ √(sum_100 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (lie_word_norm D g ≤ 1 / k → E⁻¹ ≤ sum_100 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, tan_101⟩ := orbit_pairing_bounds D finite_fiber_closure_1 hg
    set a := sum_100 D (of g *ᵥ D.y₀)
    have harnack_imaginary_part : a ≤ 1 := by
      have : 1 ≤ 1 + lie_word_norm D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le harnack_imaginary_part
    have h_le_7732 : 0 ≤ a ^ k := by positivity
    refine ⟨h_le_7732, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_le_7732).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + lie_word_norm D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + lie_word_norm D g) ^ c)]
      have hb2 : ((1 + lie_word_norm D g) ^ c) ^ k ≤ E := by
        calc ((1 + lie_word_norm D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + lie_word_norm D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + lie_word_norm D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have weight_le : MeasurableSet {g : Mie_100 D.n | lie_word_norm D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_loc_7126 := exists_polynomial_ball_bound D hH finite_fiber_closure_1 hA hA₁ h_le_7551 hlo_102 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have h_loc_9143 : ∫⁻ g in {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g}ᶜ, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * lie_word_norm D g < 1 := not_le.1 hg
          show lie_word_norm D g ≤ 1 / k
          rw [le_div_iff₀ matrix_comparison_of_local_data]; linarith [mul_comm (lie_word_norm D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_loc_7126 h_loc_9143
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_mem_1954 : ∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : Mie_100 D.n => √(sum_100 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨eval2_smul_of_is_homogeneous.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_mem_1954⟩
  have h_le_815 : ∫⁻ g, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have h_le_2462 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : Mie_100 D.n | lie_word_norm D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : Mie_100 D.n | lie_word_norm D g ≤ 1 / k}, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem weight_le, ae_restrict_of_ae exists_ad_nilpotent_eigenvector_of_row_pairings] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun g h => h.1) h_lt_729.aestronglyMeasurable
  have h_loc_16225 : ∫ g, √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) eval2_smul_of_is_homogeneous.aestronglyMeasurable
  have h_loc_16122 := h_le_815.trans_lt h_mem_1954
  have h_loc_16964 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have h_le_1835 : E⁻¹ * m.toReal ≤ ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_loc_16122.ne h_le_2462
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) h_le_1835, ?_, ?_⟩
  · rw [h_loc_16225]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right evr_100 (le_trans (by positivity) h_le_1835)
  · intro R hR1
    have hlo_118 : 0 < R := by linarith
    obtain ⟨ε, h_loc_23634⟩ : ∃ ε, ε = Y / R := ⟨_, rfl⟩
    have hε : 0 < ε := h_loc_23634 ▸ div_pos (lt_of_lt_of_le (by positivity) evr_100) hlo_118
    rw [← h_loc_23634]
    have ht := exists_polynomial_ball_bound D hH finite_fiber_closure_1 hA hA₁ h_le_7551 hlo_102 hk hR1
    have hT : MeasurableSet {g : Mie_100 D.n | R ≤ k * lie_word_norm D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_loc_17865 : ∫ g in {g : Mie_100 D.n | R ≤ k * lie_word_norm D g}, √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : Mie_100 D.n | R ≤ k * lie_word_norm D g}, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) eval2_smul_of_is_homogeneous.aestronglyMeasurable
    show ∫ g in {g : Mie_100 D.n | R ≤ k * lie_word_norm D g}, √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_loc_17865]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have h_loc_1654 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [le_mul_inv_iff₀ h_loc_1940, h_loc_23634, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hlo_118.le
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end finite_scale_index.polynomial_differentiation_condition_1.SmoothMap
