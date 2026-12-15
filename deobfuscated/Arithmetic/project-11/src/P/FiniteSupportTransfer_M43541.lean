import P.ValuationExponentNonneg_M96004

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
open NumberField IsDedekindDomain DedekindExtensions

namespace DedekindArithmetic_5

section absolute_valuation_condition_2
variable {L : Type} [Field L] [NumberField L]

def lie_word_functional_of_graph_condition (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem finite_support_transfer (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    lie_word_functional_of_graph_condition S (f + g) (f' + g') = lie_word_functional_of_graph_condition S f f' + lie_word_functional_of_graph_condition S g g' := by
  simp only [lie_word_functional_of_graph_condition, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem conditional_map_sub (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    lie_word_functional_of_graph_condition S (f - g) (f' - g') = lie_word_functional_of_graph_condition S f f' - lie_word_functional_of_graph_condition S g g' := by
  simp only [lie_word_functional_of_graph_condition, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem conditional_complexity_sum (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : lie_word_functional_of_graph_condition S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        lie_word_functional_of_graph_condition S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lie_word_functional_of_graph_condition]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          finite_support_transfer, ih]

theorem conditional_complexity_mono (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : lie_word_functional_of_graph_condition S f f' ≤ lie_word_functional_of_graph_condition S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def finite_place_conjugate_weights (w : Nat.Primes → IntegralPolynomialModel.number_field_prime_space L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => IntegralPolynomialModel.local_valuation_weight (w q) q (h y)

def finite_place_conjugate_values (w : Nat.Primes → IntegralPolynomialModel.number_field_prime_space L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (IntegralPolynomialModel.local_valuation_weight (w q) q (h y)) 0

def archimedean_conjugate_weights (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def complex_conjugate_values (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem prime_value_mul_automorphism_card (w : Nat.Primes → IntegralPolynomialModel.number_field_prime_space L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (IntegralPolynomialModel.local_valuation_weight (w q) q (h y)) = 0) :
    IntegralPolynomialModel.weighted_place_sum w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      lie_word_functional_of_graph_condition S (fun q h => φ (IntegralPolynomialModel.local_valuation_weight (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold IntegralPolynomialModel.weighted_place_sum lie_word_functional_of_graph_condition
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra h_mem_1460
  exact hq (by simp [hS q h_mem_1460])

end absolute_valuation_condition_2

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def prime_transfer_weight (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (transfer_invariant_valuation_predicate : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ)
    (P : Fin d → IntegralPolynomialModel.number_field_prime_space F) : ℝ :=
  ∑ a, (IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight W q) (σ (A a) x₀) - local_height_term W (σ (A a) x₀)
      (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + IntegralPolynomialModel.local_valuation_weight W q (d.factorial :
        L)) + 1 else 0) -
    IntegralPolynomialModel.local_valuation_weight W q (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det

theorem finite_place_height_sum_bound (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (transfer_invariant_valuation_predicate : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : IntegralPolynomialModel.number_field_prime_space L}
    {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → IntegralPolynomialModel.number_field_prime_space F) :
    ∑ a, (max (IntegralPolynomialModel.local_valuation_weight w q (h (σ (A a) x₀))) 0 + IntegralPolynomialModel.local_valuation_weight w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, local_height_term (transform_finite_place h w) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + IntegralPolynomialModel.local_valuation_weight w q
            (d.factorial : L)) + 1 else 0) -
        IntegralPolynomialModel.local_valuation_weight w q (h (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det) ≤
      prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place h w) q P := by
  have h_loc_8932 : ∀ y : L, max (IntegralPolynomialModel.local_valuation_weight w q (h y)) 0 + IntegralPolynomialModel.local_valuation_weight w q (h
      (1 - y)) ≤
      IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (transform_finite_place h w) q) y := by
    intro y
    have := finite_local_value_lower_bound (prime_extension_transform h hw) y
    rwa [conjugate_place_weight, conjugate_place_weight] at this
  have hsum : ∑ a, (max (IntegralPolynomialModel.local_valuation_weight w q (h (σ (A a) x₀))) 0 +
      IntegralPolynomialModel.local_valuation_weight w q (h (1 - σ (A a) x₀))) -
      ∑ a, local_height_term (transform_finite_place h w) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat ≤
      ∑ a, (IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (transform_finite_place h w) q) (σ (A a) x₀) -
        local_height_term (transform_finite_place h w) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [h_loc_8932 (σ (A a) x₀)]
  unfold prime_transfer_weight
  simp only [conjugate_place_weight, map_natCast]
  linarith

def embedded_coordinate_weight (x : Fin d → L) (transfer_invariant_valuation_predicate : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, IntegralPolynomialModel.local_value (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det‖

theorem archimedean_log_sum_bound_2 (x : Fin d → L) (transfer_invariant_valuation_predicate : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det)‖ ≤
      embedded_coordinate_weight x transfer_invariant_valuation_predicate A (τ.comp (h : L →+* L)) := by
  have h_loc_8932 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ IntegralPolynomialModel.local_value
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => archimedean_local_value_lower_bound (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_loc_8932 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold embedded_coordinate_weight
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem local_height_eq_valuation_ite (τ : F →ₐ[ℚ] L) {P : IntegralPolynomialModel.number_field_prime_space F} {W : IntegralPolynomialModel.number_field_prime_space L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    local_height_term W (τ x₀) (IntegralPolynomialModel.submodule_exponent P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (IntegralPolynomialModel.submodule_exponent P (q : F) : ℝ) else 1 := by
  have e1 := valuation_eq_one_iff_2 hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuation_eq_one_iff_2 hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((IntegralPolynomialModel.submodule_exponent P (q : F)).toNat : ℕ) : ℝ) = (IntegralPolynomialModel.submodule_exponent P (q : F)
      : ℝ) := by
    have h0 : ((IntegralPolynomialModel.submodule_exponent P (q : F)).toNat : ℤ) = IntegralPolynomialModel.submodule_exponent P (q : F) :=
      Int.toNat_of_nonneg (valuation_exponent_nonneg (finite_place_valuation_nat_cast_le_one P q))
    exact_mod_cast h0
  unfold local_height_term
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem weighted_prime_log_sum_bound (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_loc_5629 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have exh_100 := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h_le_234 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) exh_100
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have h_loc_18314 : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum h_loc_5629
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end DedekindArithmetic_5

open DedekindArithmetic_5 in
theorem integral_polynomial_model_estimate : IntegralPolynomialModel.dedekind_ideal_condition_of_norm_bounds := by
  intro h_loc_20356 hFI hIP h_ne_zero_522 h_loc_6968 h_loc_6647 h_loc_13446 h_le_1613 h_le_1577 L F _ _ _ _ _ d s σ x₀ ζ transfer_invariant_valuation_predicate A hd hgen dif_105
  classical
  have exists_normalized_moment_derivative : 0 < d := hd ▸ Module.finrank_pos
  have h_le_3399 : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_le_card_galois_group (σ ⟨0, exists_normalized_moment_derivative⟩)
  have h_loc_24413 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast exists_normalized_moment_derivative.trans_le h_le_3399
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, exists_normalized_moment_derivative⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, exists_normalized_moment_derivative⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => specialization_comparison (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    exists_uniform_section_delta ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (transform_finite_place h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, valuation_transform_finite_place]
    rfl
  choose H h_loc_22190 h_loc_24104 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    galois_embedding_estimate h_loc_20356 hFI hIP h_ne_zero_522 h_loc_6968 σ x₀ ζ transfer_invariant_valuation_predicate A hgen dif_105 h_le_3399 (prime_extension_transform h (hw₀ q)) (P q h)
        (hPc q h)
  choose exists_integral_tuple_of_valuation_bounds _ h_loc_2824 using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose reduction_parameter_condition h_arg_13758 h_arg_12885 using fun h : L ≃ₐ[ℚ] L =>
    determinant_transfer_identity h_loc_6968 ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate A hgen.ne dif_105 (τ₀.comp (h : L →+* L))
  obtain ⟨h_arg_3147, -, h_arg_8242⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => embedded_coordinate_weight (fun i => σ i x₀) transfer_invariant_valuation_predicate A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → IntegralPolynomialModel.TensorDensityOperator d | IntegralPolynomialModel.complement_jacobian ζ
      (fun i => σ i x₀) transfer_invariant_valuation_predicate J ≠ 0},
      tuple_exceptional_places (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate J)) ∪
      (⋃ b ∈ {b : IntegralPolynomialModel.TensorDensityOperator d | b.exists_valuation_adapted_coordinates ζ (fun i => σ i x₀) ≠ 0},
      tuple_exceptional_places (b.exists_valuation_adapted_coordinates ζ (fun i => σ i x₀))) ∪
      (tuple_exceptional_places (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det ∪ tuple_exceptional_places ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (tuple_exceptional_places (σ i x₀) ∪ tuple_exceptional_places (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J blo_104 => exceptional_places_finite blo_104).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => exceptional_places_finite hb)).union
      ((exceptional_places_finite dif_105).union (exceptional_places_finite hfac))).union
      (Set.finite_iUnion fun i => (exceptional_places_finite (hgen.ne i).1).union
          (exceptional_places_finite (hsub i)))
  set S := hfin.toFinset with hS
  have h_loc_4021 : ∀ q ∉ S, ∀ J, IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate J ≠ 0 →
      q ∉ tuple_exceptional_places (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate J) :=
    fun q hq J blo_104 hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) blo_104 hb)))))
  have h_le_6888 : ∀ q ∉ S, ∀ b : IntegralPolynomialModel.TensorDensityOperator d, b.exists_valuation_adapted_coordinates ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ tuple_exceptional_places (b.exists_valuation_adapted_coordinates ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have h_loc_6601 : ∀ q ∉ S, q ∉ tuple_exceptional_places (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have h_loc_6032 : ∀ q ∉ S, q ∉ tuple_exceptional_places ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have h_le_2334 : ∀ q ∉ S, ∀ i, q ∉ tuple_exceptional_places (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have h_loc_5692 : ∀ q ∉ S, ∀ i, q ∉ tuple_exceptional_places (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have house_zero_2 : ∀ y : L, (∀ q ∉ S, q ∉ tuple_exceptional_places y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      IntegralPolynomialModel.local_valuation_weight (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← conjugate_place_weight]
    exact local_weight_eq_zero_off_exceptional (prime_extension_transform h (hw₀ q)) (hy q hq)
  refine ⟨fun q => transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q), fun q => H q (exists_integral_tuple_of_valuation_bounds q), τ₀.comp (h_arg_3147 : L →+* L),
    reduction_parameter_condition h_arg_3147, fun q => ⟨prime_extension_transform _ (hw₀ q), h_loc_22190 q (exists_integral_tuple_of_valuation_bounds q)⟩, (h_arg_13758 h_arg_3147).1,
    (h_arg_13758 h_arg_3147).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-IntegralPolynomialModel.local_valuation_weight (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) q (IntegralPolynomialModel.complement_jacobian ζ
          (fun i => σ i x₀) transfer_invariant_valuation_predicate (H q (exists_integral_tuple_of_valuation_bounds q))) -
        IntegralPolynomialModel.local_tensor_height ζ
            (fun i => σ i x₀) (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) (H q (exists_integral_tuple_of_valuation_bounds q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra h_mem_1460
    apply hq
    have blo_104 := (h_loc_22190 q (exists_integral_tuple_of_valuation_bounds q)).1
    have hO := prime_extension_transform (exists_integral_tuple_of_valuation_bounds q) (hw₀ q)
    have h1 := local_weight_eq_zero_off_exceptional hO (h_loc_4021 q h_mem_1460 _ blo_104)
    have h2 : IntegralPolynomialModel.local_tensor_height ζ
        (fun i => σ i x₀) (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) (H q (exists_integral_tuple_of_valuation_bounds q)) = 0 := by
      unfold IntegralPolynomialModel.local_tensor_height
      have szp_100 : ∀ a, (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)).valuation L
          ((H q (exists_integral_tuple_of_valuation_bounds q) a).exists_valuation_adapted_coordinates ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra wed_100
          exact h_le_6888 q h_mem_1460 _ (specialization_of_discriminant_ne_zero blo_104 a) ⟨_, hO, wed_100⟩
      simp only [szp_100, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have h_loc_11165 : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have rational_function_derivation_identity : lie_word_functional_of_graph_condition S (fun q h => prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place h (w₀ q)) q (P q h))
      (fun h => embedded_coordinate_weight (fun i => σ i x₀) transfer_invariant_valuation_predicate A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-IntegralPolynomialModel.local_valuation_weight (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) q
        (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate (H q (exists_integral_tuple_of_valuation_bounds q))) -
        IntegralPolynomialModel.local_tensor_height ζ
            (fun i => σ i x₀) (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) (H q (exists_integral_tuple_of_valuation_bounds q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (h_arg_3147 : L →+* L))
            (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate (reduction_parameter_condition h_arg_3147))‖) := by
    unfold lie_word_functional_of_graph_condition
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) q
              (P q (exists_integral_tuple_of_valuation_bounds q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) q
              (P q (exists_integral_tuple_of_valuation_bounds q)) :=
              Finset.sum_le_sum fun h _ => h_loc_2824 q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have exh_100 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) q
            (P q (exists_integral_tuple_of_valuation_bounds q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 exh_100
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_loc_24104 q (exists_integral_tuple_of_valuation_bounds q)) exh_100) h_loc_24413.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, embedded_coordinate_weight (fun i => σ i x₀) transfer_invariant_valuation_predicate A (τ₀.comp (h_arg_3147 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => h_arg_8242 h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * embedded_coordinate_weight (fun i => σ i x₀) transfer_invariant_valuation_predicate A
            (τ₀.comp (h_arg_3147 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_arg_12885 h_arg_3147) h_loc_24413.le
  have rat_func_derivation_identity : lie_word_functional_of_graph_condition S ((∑ a, (finite_place_conjugate_values w₀ (σ (A a) x₀) + finite_place_conjugate_weights w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        local_height_term (transform_finite_place h (w₀ q)) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + IntegralPolynomialModel.local_valuation_weight (w₀ q) q (d.factorial : L)) + 1 else 0) -
      finite_place_conjugate_weights w₀ (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det)
      ((∑ a, (complex_conjugate_values τ₀ (σ (A a) x₀) + archimedean_conjugate_weights τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - archimedean_conjugate_weights τ₀
      (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det) ≤
          lie_word_functional_of_graph_condition S (fun q h => prime_transfer_weight σ x₀ transfer_invariant_valuation_predicate A (transform_finite_place h (w₀ q)) q (P q h))
        (fun h => embedded_coordinate_weight (fun i => σ i x₀) transfer_invariant_valuation_predicate A (τ₀.comp (h : L →+* L))) := by
    refine conditional_complexity_mono S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, finite_place_conjugate_values, finite_place_conjugate_weights]
      exact finite_place_height_sum_bound σ x₀ transfer_invariant_valuation_predicate A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, complex_conjugate_values, archimedean_conjugate_weights,
        Finset.sum_const_zero, sub_zero]
      exact archimedean_log_sum_bound_2 (fun i => σ i x₀) transfer_invariant_valuation_predicate A τ₀ h
  rw [conditional_map_sub, conditional_map_sub, conditional_map_sub, conditional_complexity_sum, conditional_complexity_sum] at rat_func_derivation_identity
  simp only [finite_support_transfer] at rat_func_derivation_identity
  have number_field_polynomial_4 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * AbcStatement_1.ht x₀ ≤
      lie_word_functional_of_graph_condition S (finite_place_conjugate_values w₀ (σ (A a) x₀)) (complex_conjugate_values τ₀ (σ (A a) x₀)) := by
    intro a
    have e := prime_value_mul_automorphism_card w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [house_zero_2 _ (fun q hq => h_le_2334 q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * IntegralPolynomialModel.weighted_place_sum w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (h_le_1613 h_loc_13446 L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) h_loc_24413.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have double_block_equiv_1 : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ tuple_exceptional_places y) →
      lie_word_functional_of_graph_condition S (finite_place_conjugate_weights w₀ y) (archimedean_conjugate_weights τ₀ y) = 0 := by
    intro y hy hyS
    have e := prime_value_mul_automorphism_card w₀ τ₀ id y S (fun q hq h => by simp [house_zero_2 _ hyS q hq h])
    rw [h_loc_6647 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have specialize_rename_eq_aeval : ∀ a, lie_word_functional_of_graph_condition S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      local_height_term (transform_finite_place h (w₀ q)) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := h_le_1577 h_loc_13446 L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ h_loc_24413, hd] at e
    have he : lie_word_functional_of_graph_condition S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        local_height_term (transform_finite_place h (w₀ q)) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (IntegralPolynomialModel.submodule_exponent (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold lie_word_functional_of_graph_condition
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [local_height_eq_valuation_ite (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have h_mem_2426 : ∑ q ∈ S, IntegralPolynomialModel.local_valuation_weight (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := double_block_equiv_1 _ hfac h_loc_6032
    unfold lie_word_functional_of_graph_condition finite_place_conjugate_weights archimedean_conjugate_weights at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        h_loc_11165] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, IntegralPolynomialModel.local_valuation_weight (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left h_loc_24413.ne']
  have submodule_criterion : lie_word_functional_of_graph_condition S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + IntegralPolynomialModel.local_valuation_weight (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := weighted_prime_log_sum_bound S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => IntegralPolynomialModel.local_valuation_weight (w₀ q) q (d.factorial : L))
      (fun q => local_weight_nonneg_of_valuation_le_one (hw₀ q) (finite_place_valuation_nat_cast_le_one _ _))
    rw [h_mem_2426] at hc
    unfold lie_word_functional_of_graph_condition
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_11165]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h_loc_24413.le
    linarith
  have h_loc_13180 : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement_1.ht x₀) ≤ ∑ a : Fin s,
      (lie_word_functional_of_graph_condition S (finite_place_conjugate_values w₀ (σ (A a) x₀)) (complex_conjugate_values τ₀ (σ (A a) x₀)) +
        lie_word_functional_of_graph_condition S (finite_place_conjugate_weights w₀ (1 - σ (A a) x₀)) (archimedean_conjugate_weights τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (number_field_polynomial_4 a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (double_block_equiv_1 _ (hsub (A a)) fun q hq => h_loc_5692 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have h_loc_2911 : ∑ a : Fin s, lie_word_functional_of_graph_condition S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      local_height_term (transform_finite_place h (w₀ q)) (σ (A a) x₀) (IntegralPolynomialModel.submodule_exponent (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => specialize_rename_eq_aeval a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have submodule_criterion_eq := double_block_equiv_1 _ dif_105 h_loc_6601
  have h_loc_3471 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (AbcStatement_1.ht x₀ - (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-IntegralPolynomialModel.local_valuation_weight (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) q
        (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate (H q (exists_integral_tuple_of_valuation_bounds q))) -
        IntegralPolynomialModel.local_tensor_height ζ
            (fun i => σ i x₀) (transform_finite_place (exists_integral_tuple_of_valuation_bounds q) (w₀ q)) (H q (exists_integral_tuple_of_valuation_bounds q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (h_arg_3147 : L →+* L))
            (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate (reduction_parameter_condition h_arg_3147))‖) := by
    have h_loc_16034 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (AbcStatement_1.ht x₀ - (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement_1.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [h_loc_16034]
    refine le_trans ?_ (rat_func_derivation_identity.trans rational_function_derivation_identity)
    rw [submodule_criterion_eq, sub_zero]
    exact sub_le_sub (sub_le_sub h_loc_13180 h_loc_2911) submodule_criterion
  have h_le_4222 := le_of_mul_le_mul_left h_loc_3471 h_loc_24413
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_le_7775 : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := h_loc_24413.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have lift_compatibility_of_intertwining := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have level_subgroup_of_matrix_and_polynomial := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have polynomial_bound_of_joint_filtration := mul_le_mul_of_nonneg_left exc_100 hsn
    nlinarith
  have h_loc_1493 : (s : ℝ) * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (AbcStatement_1.ht x₀ - (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [h_loc_1493]
  linarith

end ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
