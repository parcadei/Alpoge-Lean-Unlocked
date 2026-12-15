import P.InseparableResidueComparison_M45289
import P.BracketQuadraticFormLe_M91966
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties_1.E.IntegralPolynomial_2
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22

theorem fin_cons_eq_indicator_sum {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem derivation_power_expansion {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, period_endomorphism_algebra (J' a)] [∀ a, period_endomorphism_algebra (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : NormalLevelSubgroup)
include K
theorem coordinate_field_sigma (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, J (σ b), IsHypersurfacePresentation Δ i → complex_coordinate_families_condition Δ fun b => G (σ b) (i b)) : InseparableResidueComparison Γ G := h _ _ (m768693 K) _ (hypersurface_sigma_snd K)
theorem independent_residue_weight (m : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ G) {i : ∀ b, J (σ b)} (hi : IsHypersurfacePresentation Δ i) : complex_coordinate_families_condition Δ fun b => G (σ b) (i b) := by
  have a := filtered_coefficient_height_estimate K (reindex_sigma_of_admissible K m hi) h
  exact a
theorem coordinate_field_apply (h : InseparableResidueComparison Γ G) {i : ∀ a, J a} (hi : IsHypersurfacePresentation Γ i) : complex_coordinate_families_condition Γ fun a => G a (i a) := independent_residue_weight K (differential_lie_comparison_id K) h hi
theorem inseparable_comparison_comp (m : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ G) : InseparableResidueComparison Δ fun b => G (σ b) :=
  coordinate_field_sigma K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := independent_residue_weight K (exists_computable_bound K m μ) h hi
    exact a
theorem polynomial_expression_bound_reindex (m : DifferentialLieComparison Γ Δ σ) {Z : Γ.α → Set ℂ} (h : PolynomialExpressionBound Γ Z) : PolynomialExpressionBound Δ fun b => Z (σ b) := by
  have a := optional_place_transition K m h
  exact a
theorem residue_comparison_of_hypersurface (h : InseparableResidueComparison Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : IsHypersurfacePresentation Γ ι) : InseparableResidueComparison Γ fun a => G a ∘ ι a :=
  coordinate_field_sigma K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := hypersurface_presentation_reindex K μ hι
    have d := hypersurface_apply K s hi
    have a := independent_residue_weight K μ h d
    exact a
theorem hypersurface_presentation_inr_1 {v : ∀ a, J a} (h : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.prime_power_move_estimate Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem is_term_zero : IsTerm Γ fun _ => (0 : ℂ) := is_term_congr (K.homogeneous_term_weight.2.1 Γ (fun _ => 0) (bounded_polynomial_projection (0 : ℤ))) fun _ => Int.cast_zero
theorem equality_indicator_is_term (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ u) : IsTerm Γ fun a => if n a = u a then 1 else 0 :=
  (K.homogeneous_term_weight.1 Γ _ _ (is_term_complex_one K) (is_term_zero K)).2.2.2.2.2 (fun a => n a = u a) (definable_hypersurface_equality K (ι := fun _ => ℕ) h h')
theorem linear_presentation_nat_sub (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ u) : GeometricallyPrimeLinearPresentation Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : mv_polynomial_data_condition) (t : SelfAdjointLieProjection Γ V)
include P t
theorem coordinate_field_variable {i : ∀ a, V a} (h : IsHypersurfacePresentation Γ i) : complex_coordinate_families_condition Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem coordinate_field_const (h : IsTerm Γ F) : complex_coordinate_families_condition Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem coordinate_condition_add (h : complex_coordinate_families_condition Γ f) (h' : complex_coordinate_families_condition Γ g) : complex_coordinate_families_condition Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem coordinate_field_mul_1 (h : complex_coordinate_families_condition Γ f) (h' : complex_coordinate_families_condition Γ g) : complex_coordinate_families_condition Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem coordinate_field_condition_sub (h : complex_coordinate_families_condition Γ f) (h' : complex_coordinate_families_condition Γ g) : complex_coordinate_families_condition Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem coordinate_field_condition_pow (h : complex_coordinate_families_condition Γ f) (h' : GeometricallyPrimeLinearPresentation Γ n) : complex_coordinate_families_condition Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem coordinate_field_det (hn : GeometricallyPrimeLinearPresentation Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : InseparableResidueComparison Γ A) : complex_coordinate_families_condition Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem cont_diff_at_matrix_pullback (t' : SelfAdjointLieProjection Γ J) (h : InseparableResidueComparison Γ G) : complex_coordinate_families_condition Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem coordinate_condition_prod_1 (t' : SelfAdjointLieProjection Γ J) (h : InseparableResidueComparison Γ G) : complex_coordinate_families_condition Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem residue_comparison_sum_elim (t' : SelfAdjointLieProjection Γ J) (h : InseparableResidueComparison Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : InseparableResidueComparison Γ G') : InseparableResidueComparison Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : NormalLevelSubgroup) (P : mv_polynomial_data_condition)
include K P
theorem coordinate_field_cons (t : SelfAdjointLieProjection Γ V) (hc : GeometricallyPrimeLinearPresentation Γ c) (hf : complex_coordinate_families_condition Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : InseparableResidueComparison Γ H) {i : ∀ a, Fin (c a + 1)} (hi : IsHypersurfacePresentation Γ i) :
    complex_coordinate_families_condition Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : GeometricallyPrimeLinearPresentation Γ fun a => (i a).1 := (presentation_iff_geometry_fst K (n := fun a => c a + 1)).1 hi
  have c₁ := self_adjoint_of_geometrically_prime K hc
  have e₁ := equality_indicator_is_term K i₁ (algebraic_relation_of_cofinite_specializations 0)
  have a1 := coordinate_field_mul_1 P t (coordinate_field_const P t e₁) hf
  have a2 : InseparableResidueComparison Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    coordinate_field_sigma K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := lie_projection_bound_mono K μ t
      have i₂ := mul_le_small_rpow K μ i₁
      have j₁ : GeometricallyPrimeLinearPresentation Δ fun b => (j b).1 := (presentation_iff_geometry_fst K (n := fun b => c (σ b))).1 hj
      have e₂ := equality_indicator_is_term K i₂ (succ_le_mul_of_two_le j₁)
      have h₂ := independent_residue_weight K μ hH hj
      have a := coordinate_field_mul_1 P t₂ (coordinate_field_const P t₂ e₂) h₂
      exact a
  have a := coordinate_condition_add P t a1 (cont_diff_at_matrix_pullback P t c₁ a2)
  exact coordinate_field_condition_congr_1 a fun b => fin_cons_eq_indicator_sum (f b) (H b) (i b)
theorem coordinate_condition_pderiv (t : SelfAdjointLieProjection Γ V) (hc : GeometricallyPrimeLinearPresentation Γ c) (hf : complex_coordinate_families_condition Γ f) {j : ∀ a, V a} (hj : IsHypersurfacePresentation Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : IsHypersurfacePresentation Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : IsHypersurfacePresentation Γ i) :
    complex_coordinate_families_condition Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := coordinate_field_condition_pderiv K t hf hj
  have a2 : InseparableResidueComparison Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    coordinate_field_sigma K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := lie_projection_bound_mono K μ t
      have f₂ := filtered_coefficient_height_estimate K μ hf
      have κ₂ := hypersurface_presentation_reindex K μ hκ
      have d := hypersurface_apply K κ₂ hk
      have a := coordinate_field_condition_pderiv K t₂ f₂ d
      exact a
  have a := coordinate_field_cons K P t hc a1 a2 hi
  exact coordinate_field_condition_congr_1 a fun b => derivation_power_expansion (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : GeometricallyPrimeLinearPresentation Γ N) (hc : GeometricallyPrimeLinearPresentation Γ c) {H : ∀ a, Fin (c a) → is_polynomial_map (N a) ℂ} (hH : InseparableResidueComparison Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : IsHypersurfacePresentation Γ κ)
include hN hc hH hκ
theorem coordinate_condition_variable {j s : ∀ a, Fin (N a)} (hj : IsHypersurfacePresentation Γ j) (hs : IsHypersurfacePresentation Γ s) : complex_coordinate_families_condition Γ fun a => idempotent_lift_bound (H a) (κ a) (j a) (X (s a)) := by
  have t := self_adjoint_of_geometrically_prime K hN
  have x := coordinate_field_variable P t hs
  have A : InseparableResidueComparison Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → is_polynomial_map (N a) ℂ) q.1) :=
    coordinate_field_sigma K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → is_polynomial_map (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (product_presentation_iff K).1 hq
      have t₂ := lie_projection_bound_mono K μ t
      have c₂ := mul_le_small_rpow K μ hc
      have x₂ := filtered_coefficient_height_estimate K μ x
      have H₂ := inseparable_comparison_comp K μ hH
      have j₂ := hypersurface_presentation_reindex K μ hj
      have κ₂ := hypersurface_presentation_reindex K μ hκ
      have b := coordinate_field_cons K P t₂ c₂ x₂ H₂ d.1
      have a := coordinate_condition_pderiv K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := coordinate_field_det P t (succ_le_mul_of_two_le hc) A
  exact a
theorem coordinate_field_product_det (hn : GeometricallyPrimeLinearPresentation Γ n) (hu : GeometricallyPrimeLinearPresentation Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : IsHypersurfacePresentation Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : IsHypersurfacePresentation Γ S) :
    complex_coordinate_families_condition Γ fun a => ∏ r, (Matrix.of fun i j => idempotent_lift_bound (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := self_adjoint_of_geometrically_prime K hN
  have A : InseparableResidueComparison Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => idempotent_lift_bound (H a) (κ a) (ν a i) (X (S a r j))).det :=
    coordinate_field_sigma K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => idempotent_lift_bound (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := lie_projection_bound_mono K μ t
      have n₂ := mul_le_small_rpow K μ hn
      have S₂ := hypersurface_presentation_reindex K μ hS
      have S₃ := hypersurface_apply K S₂ hr
      have B : InseparableResidueComparison Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => idempotent_lift_bound (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        coordinate_field_sigma K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => idempotent_lift_bound (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := exists_computable_bound K μ μ'
          have d := (product_presentation_iff K).1 hq
          have N₃ := mul_le_small_rpow K M hN
          have c₃ := mul_le_small_rpow K M hc
          have H₃ := inseparable_comparison_comp K M hH
          have κ₃ := hypersurface_presentation_reindex K M hκ
          have h_loc_14832 := hypersurface_presentation_reindex K M hν
          have S₄ := hypersurface_presentation_reindex K μ' S₃
          have j := hypersurface_apply K h_loc_14832 d.1
          have s := hypersurface_apply K S₄ d.2
          have a := coordinate_condition_variable K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := coordinate_field_det P t₂ n₂ B
      exact a
  have a := coordinate_condition_prod_1 P t (self_adjoint_of_geometrically_prime K hu) A
  exact a
theorem residue_comparison_reindex (hn : GeometricallyPrimeLinearPresentation Γ n) (hu : GeometricallyPrimeLinearPresentation Γ u) {e : Γ.α → ℕ} (he : GeometricallyPrimeLinearPresentation Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → is_polynomial_map (N a) ℂ} (hγ : InseparableResidueComparison Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : IsHypersurfacePresentation Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (wed_100 : IsHypersurfacePresentation Γ v) (hw : IsHypersurfacePresentation Γ w) :
    complex_coordinate_families_condition Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := self_adjoint_of_geometrically_prime K hN
  have n₁ := succ_le_mul_of_two_le hn
  have d := (product_presentation_iff K).1 wed_100
  have d' := (product_presentation_iff K).1 hw
  have p := coordinate_field_product_det K P hN hc hH hκ n₁ hu hν d.2
  have p' := coordinate_field_product_det K P hN hc hH hκ n₁ hu hν d'.2
  have x := coordinate_field_condition_pow P t (coordinate_field_variable P t d.1) he
  have x' := coordinate_field_condition_pow P t (coordinate_field_variable P t d'.1) he
  have g₁ := coordinate_field_apply K hγ wed_100
  have g₂ := coordinate_field_apply K hγ hw
  have a := coordinate_field_condition_sub P t (coordinate_field_mul_1 P t (coordinate_field_mul_1 P t x' p') g₁) (coordinate_field_mul_1 P t (coordinate_field_mul_1 P t x p) g₂)
  exact a

end ProjectiveVarieties_1.E.IntegralPolynomial_2
