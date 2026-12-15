module
public import P.ExistsAlgClosedValuationExtension_M83298
public import P.SublatticeShiftAndTailConditions_M67825

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.polynomial_system_elimination_condition
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime w_arith.V.weighted_order_bound.is_surjective_mod_prime.PrimeNorms

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem mul_le_one_1 {a b : ℚ} (ha : a ≤ 1) (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb analytic_polynomial_condition_of_special_linear zero_le_one).trans_eq (one_mul 1)


theorem vec_mul_inv_eq_update_row_det_div (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem exists_basis_with_bounded_coordinates (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < hilbert_growth_and_card_bound w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have eva_108 : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [hilbert_growth_and_card_bound] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = hilbert_growth_and_card_bound w A := hg
  have dif_105 : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, dif_105, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [vec_mul_inv_eq_update_row_det_div, map_div₀, div_le_one (w.pos dif_105), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr dif_105), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem linear_forms_determinant_bound {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def rational_approximation_condition (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, rational_place_norm w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def rational_matrix_approximation_condition (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, rational_place_norm w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem short_vector_estimate (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (short : small_dual_vector_or_bounded_matrix) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (h_loc_15028 : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, rational_approximation_condition R ρ D M θ) ∨ ∃ e P, rational_matrix_approximation_condition R ρ D M e P := by
  classical
  choose g hg hc using fun w => exists_basis_with_bounded_coordinates (exists_alg_closed_valuation_extension w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases h_loc_15028 w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have h_le_3333 : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (h_le_3333 _).symm⟩)
  have mat_106 : ∀ w (z : ℚ), exists_alg_closed_valuation_extension w z = rational_place_norm w z := exists_finsupp_finite_place_exponents.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), exists_alg_closed_valuation_extension (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [mat_106] at hz
    simp only [rational_place_norm, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, h_ne_zero_1249, h_arg_13251, h_le_2273⟩ | ⟨e, he0, heq, torsion_points_modular_matrix_property⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, h_ne_zero_1249, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [rational_place_norm] using h_le_2273 k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := h_arg_13251 q k
        simp only [rational_place_norm, Option.elim]
        exact_mod_cast h1
    · apply den_eq_one_of_padic_norm_le_one
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine mul_le_one_1 (h_arg_13251 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (h_le_2273 k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set h_loc_21445 : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with h_arg_5886
    have is_unit_of_matrix_base_change : ∀ h, (Int.castRingHom ℚ).mapMatrix (h_loc_21445 h) = A h := fun h => by
      ext b a
      simp [hA, h_arg_5886, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have h_loc_3858 : ∀ h, (((h_loc_21445 h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← is_unit_of_matrix_base_change h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(h_loc_21445 h).adjugate b k, by rw [← is_unit_of_matrix_base_change h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, h_le_3333]
    have hΔ : ∀ w, (h_loc_21445 (g w)).det ≠ 0 := fun w h0 => by
      have e := h_loc_3858 (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have hlo_102 : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (h_loc_21445 h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((h_loc_21445 h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have h_loc_233 : ∀ w, P = ((h_loc_21445 (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((h_loc_21445 h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have h_loc_17611 : (1 : ℝ) ≤ D * M := by nlinarith
    have h_loc_23078 : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have h_le_7760 : ∀ h, |((h_loc_21445 h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := linear_forms_determinant_bound (h_loc_23078 h)
      rw [← h_loc_3858] at this
      simpa using this
    have h_le_759 : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine linear_forms_determinant_bound fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact h_loc_23078 h i j
    have dimension_eq : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ h_loc_17611)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [rational_place_norm, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [mat_106] at this
                simpa [rational_place_norm] using this
              · simpa using torsion_points_modular_matrix_property k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact mul_le_one_1 (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [rational_place_norm, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((h_loc_21445 h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact h_le_7760 h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ dimension_eq (Finset.card_le_univ _)
    · apply den_eq_one_of_padic_norm_le_one
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((h_loc_21445 (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (hlo_102 (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← h_loc_3858] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine mul_le_one_1 (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact mul_le_one_1 (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((h_loc_21445 (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((h_loc_21445 (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((h_loc_21445 (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((h_loc_21445 h).det).natAbs : ℕ) : ℚ) *
          ((((h_loc_21445 (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [h_loc_233 (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact mul_le_one_1 (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((h_loc_21445 (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((h_loc_21445 (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (hlo_102 (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← h_loc_3858, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((h_loc_21445 (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (h_le_759 _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using torsion_points_modular_matrix_property k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.polynomial_system_elimination_condition

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime.polynomial_system_elimination_condition
  w_arith.V.weighted_order_bound.is_surjective_mod_prime.PrimeNorms Matrix

theorem prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15 := by
  intro values eventually_uniform_galois_estimate exists_finsupp_finite_place_exponents limit short 𝒮 X Φ r v μ hΦ wed_100 ε hε
  classical
  obtain ⟨exists_homogeneous_polynomial_over_algebra, -, -, -, -, valuation_sum_le_bound, -, nonarchimedean_det_le_prod⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => derivation_coordinates X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set valuation_filtration_piece : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w with h_loc_15205
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set polynomial_ideal_point_set_condition : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with h_exists_127
  set InvolutionPreservingRepresentation : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with h_le_69
  have first_period_eq : ∀ i, 0 ≤ InvolutionPreservingRepresentation i := fun i => by simp only [h_le_69]; positivity
  have h_lt_505 : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < polynomial_ideal_point_set_condition i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have h_loc_19600 : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have packing_degree_bound_1 : SublatticeShiftAndTailConditions 𝒮 fun i => (polynomial_ideal_point_set_condition i : ℝ) := by
    simp only [h_exists_127, Nat.cast_prod]
    exact bounded_sum_absolute_value_prod _ fun p _ => (bounded_sum_den_and_abs (h_loc_19600 p)).1
  have matrix_family_bounded_sum : SublatticeShiftAndTailConditions 𝒮 InvolutionPreservingRepresentation := (bounded_sum_absolute_value_const 1).add (bounded_sum_absolute_value_sum _ fun p _ => (bounded_sum_den_and_abs (h_loc_19600 p)).2)
  have h_loc_4204 : SublatticeShiftAndTailConditions 𝒮 ρ := bounded_sum_exp_scale (-μ)
  have h_loc_10104 : SublatticeShiftAndTailConditions 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (bounded_sum_absolute_value_const _).mul (bounded_sum_exp_scale μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (valuation_filtration_piece i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ wed_100 wed_100 rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, rational_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) θ) ∨
      ∃ e P, rational_matrix_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) e P := by
    refine hvol.mono fun i hi => short_vector_estimate exists_finsupp_finite_place_exponents short (xs i) (valuation_filtration_piece i) (fun w f => ?_) hi (h_lt_505 i) (hD0 i)
      (fun f a => den_mul_eq_one_of_dvd (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.parametrization_support_condition i w f
    · left
      funext a
      simp [h_loc_15205, exists_complementary_rank_minor, h, hxs, hy]
    · right
      funext a
      simp [h_loc_15205, exists_complementary_rank_minor, h]
  have h_loc_2086 : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      der_108 v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => nonarchimedean_det_le_prod (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (exists_homogeneous_polynomial_over_algebra 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (der_108 v fun k => (g k : X.K)) := by
      rw [der_108, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have spe_100 : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [spe_100, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, rational_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, rational_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, rational_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      eventually_height_le_of_den_and_abs (P := polynomial_ideal_point_set_condition) (B := fun i => r * ρ i * InvolutionPreservingRepresentation i)
        (packing_degree_bound_1.mul ((bounded_sum_absolute_value_const 1).add (((bounded_sum_absolute_value_const r).mul h_loc_4204).mul matrix_family_bounded_sum)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, h_loc_12274, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (exists_homogeneous_polynomial_over_algebra 0))).exists
      apply hi.1
      funext a
      rw [← h_loc_12274 a, h0]
      simpa using hzi
    · filter_upwards [hspec, h_loc_2086, Filter.eventually_all.2 hΘ] with i hi hj h_loc_12274
      intro w
      obtain ⟨g, c, dif_105, hcb, hsum⟩ := hi.2.1 w
      have szp_100 : ∀ k, X.parametrization_support_condition i w (g k) := fun k => by
        by_contra hk
        exact dif_105 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [h_loc_15205, exists_complementary_rank_minor, hk])
      have height_bihomogeneous_le : ∀ k a, valuation_filtration_piece i w (g k) a = xs i (g k) a := fun k a => by simp [h_loc_15205, exists_complementary_rank_minor, szp_100 k, hxs, hy]
      have h_loc_21243 : (Matrix.of fun b a => valuation_filtration_piece i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact height_bihomogeneous_le b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, szp_100 k, hcb k⟩, hj g (h_loc_21243 ▸ dif_105), fun a => ?_⟩
      rw [h_loc_12274 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [height_bihomogeneous_le]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, rational_matrix_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set eval_sum_smul_basis : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, rational_matrix_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) e P then h.choose else 0 with uniform_points_of_dehomogenization
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, rational_matrix_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, rational_matrix_approximation_condition (valuation_filtration_piece i) (ρ i) (polynomial_ideal_point_set_condition i) (InvolutionPreservingRepresentation i) (eval_sum_smul_basis i) (Ps i) :=
      hB.mono fun i hi => by simp only [uniform_points_of_dehomogenization, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have transform_complex_function : SublatticeShiftAndTailConditions 𝒮 fun i => (r.factorial : ℝ) * (polynomial_ideal_point_set_condition i * InvolutionPreservingRepresentation i) ^ r := (bounded_sum_absolute_value_const _).mul ((packing_degree_bound_1.mul matrix_family_bounded_sum).pow r)
    have h_loc_20972 : SublatticeShiftAndTailConditions 𝒮 fun i => ((r.factorial : ℝ) * (polynomial_ideal_point_set_condition i * InvolutionPreservingRepresentation i) ^ r) ^ Fintype.card (Fin r → Φ) := transform_complex_function.pow _
    have h_loc_17588 : SublatticeShiftAndTailConditions 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (polynomial_ideal_point_set_condition i * InvolutionPreservingRepresentation i) ^ r) * (polynomial_ideal_point_set_condition i * (3 ^ r / ρ i)) :=
      ((bounded_sum_absolute_value_const _).mul transform_complex_function).mul (packing_degree_bound_1.mul h_loc_10104)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (eval_sum_smul_basis i b a) ≤ C * 𝒮.J i := fun b a =>
      eventually_height_le_of_den_and_abs (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (polynomial_ideal_point_set_condition i * InvolutionPreservingRepresentation i) ^ r) * (polynomial_ideal_point_set_condition i * (3 ^ r / ρ i)))
        ((h_loc_20972.mul ((bounded_sum_absolute_value_const 1).add h_loc_17588)).mono (hspec.mono fun i hi => by
          have h0 := first_period_eq i
          have h1 := h_lt_505 i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (polynomial_ideal_point_set_condition i * InvolutionPreservingRepresentation i) ^ r) * (polynomial_ideal_point_set_condition i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => eval_sum_smul_basis i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with hme_113
    have h_loc_24041 : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = eval_sum_smul_basis i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, h_loc_10986, hd, hz⟩ := (hspec.and (h_loc_24041.and ((nonarchimedean_det_le_prod (Fin r) eL).and (exists_homogeneous_polynomial_over_algebra 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (eval_sum_smul_basis i)ᵀ := by
        ext a b
        simp [hme_113, h_loc_10986]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have h_loc_15676 : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have coefficient_linear_map_3 : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.derivation_eval_quotient v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (valuation_sum_le_bound (Fin r) Finset.univ fun b => eL a b * X.derivation_eval_quotient v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.derivation_eval_quotient v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, h_loc_24041, h_loc_15676, coefficient_linear_map_3] with i hi h_loc_10986 h_loc_13464 h_loc_205
      intro w f hf dependent_of_height_axioms
      rw [h_loc_205 ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, valuation_filtration_piece i w ⟨f, hf⟩ b * eval_sum_smul_basis i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h_loc_10986, mul_comm]
        congr 1
        simp [h_loc_15205, exists_complementary_rank_minor, dependent_of_height_axioms, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right h_loc_13464 (Real.exp_pos _).le
      · exact le_rfl

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
