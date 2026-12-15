import P.EffectiveFaltingsBoundAckermann_M88574
import P.FilteredPieceLeHomogeneousImage_M89341

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1

def AbelianVariety_1.AffineRatioCover.affine_ratio_cover_coset_condition {F : Ground_1} {A : AbelianVariety_1 F} {r : ℕ} (c : A.AffineRatioCover (r + 1)) (e : ℕ)
    (S : Set (A.FieldValuedPoint (algebraMap F Algebraic_1))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic_1), Homogeneous_1 τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic_1, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.affine_ratio_cover_point_coordinates b y)

def effective_faltings_coset_bounds_1 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground_1) [NumberField F] (A : AbelianVariety_1 F) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous_1 σ →
    (∀ y : Fin (r + 1) → Algebraic_1, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.affine_ratio_cover_point_coordinates P y ∧ Set.range P.left ⊆ X)) → c.projective_law_condition X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.FieldValuedPoint (algebraMap F Algebraic_1)) (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.FieldValuedPoint (algebraMap F Algebraic_1)), Infinite H ∧ c.affine_ratio_cover_coset_condition (e g) H ∧
        c.affine_ratio_cover_coset_condition (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight_1 (σ i) + ∑ j, ∑ l, coeffHeight_1 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem homogeneous_vanishing_point_of_smooth_coordinates {k κ L : Type} [Field k] [Field L] [Algebra k L] {r : ℕ}
    {ρ : κ → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ) (all : ∀ j, T.AnalyticGroupCoordinatesAtOne j) :
    w_arith.PolynomialBaseChange_3.HomogeneousVanishingPoint fun (P : T.WittCoordinateLift L) x => T.BaseChangeCompatibility P x where
  ne_zero := fun ⟨j, hj, _⟩ h => hj (congrFun h j)
  smul := fun {P x t} ⟨j, hj, h⟩ ht => ⟨j, mul_ne_zero ht hj, by
    rwa [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht, _root_.one_mul]⟩
  integral_scheme_condition_1 := fun {P x y} ⟨j, _, h⟩ ⟨i, hi, h'⟩ => ⟨y i * (((y i)⁻¹ • y) j * (x j)⁻¹), by
    rw [mul_smul, mul_smul, ← T.integral_scheme_condition_1 h' h, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩
  ext := fun {P Q x} ⟨j, hj, h⟩ ⟨i, hi, h'⟩ => by
    have := T.smul (u := (x j)⁻¹ * x i) (all j) h' (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
    rw [smul_smul, mul_inv_cancel_right₀ hi] at this
    exact T.ext h this
  cover := fun P => by
    obtain ⟨j, x, h⟩ := T.cover P
    have one := (T.etale_solution_reindex_iff h).1
    exact ⟨x, j, by rw [one]; exact one_ne_zero, by rwa [one, inv_one, one_smul]⟩

theorem faltings_coset_bounds_of_coordinate_compatibility (uniform_basis_bound : abelian_coordinate_compatibility) {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (h : effective_faltings_bound_1 a B) :
    effective_faltings_coset_bounds_1 a B fun g => (g + 2) ^ (2 * (g + 2) ^ 2) := by
  intro g F _ A r c V m n σ law hσ cut h_loc_11455 size h_arg_6459 h_arg_288 P z hz hP
  refine (h g F A r c V m n σ law hσ cut h_loc_11455 size h_arg_6459 h_arg_288 P z hz hP).imp_left fun ⟨H, inf, hH⟩ => ?_
  obtain ⟨n₀, ρ, T, e, -, all, is_unit_of_invertible_change⟩ := uniform_basis_bound F A r c
  have t := homogeneous_vanishing_point_of_smooth_coordinates (L := Algebraic_1) T all
  have co : w_arith.PolynomialBaseChange_3.HomogeneousVanishingPoint fun Q y => c.affine_ratio_cover_point_coordinates Q y :=
    { ne_zero := fun h => t.ne_zero ((is_unit_of_invertible_change _ _).2 h)
      smul := fun h ht => (is_unit_of_invertible_change _ _).1 (t.smul ((is_unit_of_invertible_change _ _).2 h) ht)
      integral_scheme_condition_1 := fun h h' => t.integral_scheme_condition_1 ((is_unit_of_invertible_change _ _).2 h) ((is_unit_of_invertible_change _ _).2 h')
      ext := fun h h' => Additive.ofMul.injective (e.injective (t.ext ((is_unit_of_invertible_change _ _).2 h) ((is_unit_of_invertible_change _ _).2 h')))
      cover := fun Q => (t.cover _).imp fun _ h => (is_unit_of_invertible_change Q _).1 h }
  have comm (Q R : A.FieldValuedPoint (algebraMap F Algebraic_1)) : Q * R = R * Q :=
    Additive.ofMul.injective (e.injective (by rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]))
  have one {τ : Type} (p : MvPolynomial τ F) (hp : p.totalDegree ≤ g) (f : τ → MvPolynomial (Fin (r + 1)) Algebraic_1)
      (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ g :=
    (w_arith.PolynomialBaseChange_3.total_degree_aeval_le_of_weighted_homogeneous p f hf).trans (by omega)
  obtain ⟨H', le, sub, sep, mem_of_fixed_evaluations⟩ := @w_arith.PolynomialBaseChange_3.homogeneous_vanishing_degree_bound_1 Algebraic_1 (Fin (r + 1))
    (A.FieldValuedPoint (algebraMap F Algebraic_1)) _ _ (Fin m) (Fin n) {Q | Set.range Q.left ⊆ V}
    (fun i => aeval X (σ i)) g _ _ _ _ _ _
    { (inferInstance : Group (A.FieldValuedPoint (algebraMap F Algebraic_1))) with mul_comm := comm } co
    (fun i => one _ (h_arg_6459 i) _ fun l => (totalDegree_X l).le)
    (fun y hy => by
      simp only [w_arith.PolynomialBaseChange_3.aeval_ternary_specialization, eval_X]
      exact (cut y hy).trans (exists_congr fun Q => and_comm))
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim X fun i => C (x i)) (law j l), fun j l => one _ (h_arg_288 j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim X (fun i => C (x i)) i)) = Sum.elim y x := by
          funext i
          rcases i with i | i <;> simp
        simp only [w_arith.PolynomialBaseChange_3.aeval_ternary_specialization, this]
        exact h_loc_11455 Q w y x hQ hw hy hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim (fun i => C (x i)) X) (law j l), fun j l => one _ (h_arg_288 j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim (fun i => C (x i)) X i)) = Sum.elim x y := by
          funext i
          rcases i with i | i <;> simp
        simp only [w_arith.PolynomialBaseChange_3.aeval_ternary_specialization, this]
        exact h_loc_11455 w Q x y hw hQ hx hy)
    P H hH
  have bound := w_arith.PolynomialBaseChange_3.integral_polynomial_bound_mul_le_pow (show r ≤ g by omega)
  rw [Fintype.card_fin] at sep mem_of_fixed_evaluations
  exact ⟨H', Infinite.of_injective _ (Subgroup.inclusion_injective le),
    sep.filtered_piece_le_homogeneous_image co ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    mem_of_fixed_evaluations.filtered_piece_le_homogeneous_image co ((Nat.mul_le_mul_left _ (Nat.le_add_right g 2)).trans bound), sub⟩

theorem ackermann_faltings_bounds : effective_faltings_coset_bounds_1 (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2) :=
  faltings_coset_bounds_of_coordinate_compatibility abelian_coordinate_compatibility_holds effective_faltings_bound_ackermann

end AbelianSetting_1
