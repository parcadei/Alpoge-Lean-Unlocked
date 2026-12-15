import P.HomogeneousChartData_M94907
import P.SubextensionBoundLift_M32514
import P.CyclotomicCoordinateCriterion_M56503
import P.BombieriLangHeightConjectureHolds_M88644
import P.Jump_M35996

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1 w_arith.V.EffectiveForm_1

namespace ArithmeticGeometry_3

theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem homogeneous_aeval_eq_zero_iff {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.FieldValuedPoint L}
    {x : Fin (r + 1) → L} (h : P.BaseChangeCompatibility x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
  rw [hx, aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem sized_mono {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : Sized_1 g θ p) : Sized_1 g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, effective_form_bound_mono h hq, rfl⟩

theorem polynomial_size_mono {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} {G : ω.CompleteProjectiveAdditionLaws} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.addition_law_bound_1 g θ) :
    G.addition_law_bound_1 g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, effective_form_bound_mono h hq, e⟩

theorem lem_100 {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g : ℕ) : g ≤ G g := (blo_104.1.weight_lt_of_boundary_bound g).le

theorem double_apply_le_theta_bound {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (theta_locus_at.lift (i := 0) blo_104).le (i := 2) le_rfl (by norm_num)

theorem nested_growth_le {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := blo_104.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (theta_locus_at.lift (i := 0) blo_104).le (hG.apply_le_iterate_succ (hG.lev_100 h1 h2)) (by norm_num)

theorem mul_nested_growth_le {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := blo_104.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.apply_le_iterate_succ (hG.lev_100 h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (theta_locus_at.lift (i := 0) blo_104).le (hG.mat_101 h4 h3) (by norm_num)

variable {K : Ground_1} {A : AbelianVariety_1 K} {r : ℕ} {c : A.AffineRatioCover (r + 1)}

theorem exists_homogeneous_chart_system (uniform_basis_bound : abelian_coordinate_compatibility) (presentation : JacobianSystem) (geometric_polynomial_criterion : analytic_derivative_bound)
    {G : ℕ → ℕ} (resize : normalized_addition_law_lift G) [NumberField K] {g : ℕ} {θ : K} (hc : c.homogeneous_chart_data g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : HomogeneousCoefficientSystem ρ) (G₁ : ω.CompleteProjectiveAdditionLaws)
      (f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G₁.FieldValuedPoint Algebraic_1) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), Homogeneous_1 ρ ∧ ω.IntegralSubsetMonomials ∧ ω.Closed_1 ∧
      (∀ b, ω.Λ b = ∅) ∧ effective_coset_condition_1 (G g) θ ρ ω ∧ G₁.addition_law_bound_1 g θ ∧ ω.normalized_at o ζ ∧
      ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x := by
  obtain ⟨hadj, h_loc_16384, m, n, ρ, law, hsize, hρ, h_le_6177, h_arg_9608, h_loc_11455, h_loc_20176⟩ := hc
  obtain ⟨n₀, ρ₀, h_loc_16306, G₀, f₀, h_le_1312, h_arg_7566, h_arg_12323, h_le_7423, hf₀⟩ :=
    arithmetic_geometry_condition_11.homogeneous_empty_support_case uniform_basis_bound presentation c
  have hirr := intermediate_number_field_bound_1.coordinate_criterion_of_compatibility geometric_polynomial_criterion h_le_1312 h_le_7423 hf₀
  obtain ⟨L, _, _, o, ζ, h_loc_7612, h_loc_23731, h_arg_6697, hζ⟩ := intermediate_number_field_bound_1.exists_generic_evaluation (E := Algebraic_1) h_le_1312 hirr
  have hgen : h_loc_16306.normalized_at o ζ := intermediate_number_field_bound_1.cyclotomic_coordinate_criterion h_le_1312 h_le_7423 h_loc_7612 h_loc_23731 h_arg_6697
    fun q m hq => intermediate_number_field_bound_1.homogeneous_point_criterion h_le_1312 hirr h_loc_7612 hζ hq
  haveI : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : SmoothHomogeneousPresentation := @SmoothHomogeneousPresentation.mk K _ _ r (Fin n₀) ρ₀ h_le_1312 h_loc_16306 G₀ h_arg_7566 h_arg_12323 Algebraic_1 _ _ _
  have hlo_120 : ∀ (p : G₀.FieldValuedPoint Algebraic_1) x, p.BaseChangeCompatibility x → c.affine_ratio_cover_point_coordinates (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have h_loc_254 : S.presentation_equations_condition ρ := fun q e hq => by
    rw [← h_loc_20176 q e hq]
    constructor
    · intro h P y hy
      exact (homogeneous_aeval_eq_zero_iff ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (hlo_120 p _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p))
  have h_loc_23921 : ∀ (P Q : S.G.FieldValuedPoint S.E) x y, P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := h_loc_11455 _ _ x y (Set.subset_univ _) (Set.subset_univ _) (hlo_120 P x hP) (hlo_120 Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, atom_derivative_eq_zero, h_arg_11464, h_cont_51, hlo_122, h_arg_5141, h_le_961, he⟩ :=
    resize S h_le_7423 L o ζ hgen g m n θ ρ law hadj h_loc_16384 hsize hρ h_loc_254 h_le_6177 h_arg_9608 h_loc_23921
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, atom_derivative_eq_zero, h_arg_11464, h_cont_51, hlo_122, h_arg_5141,
    h_le_961, fun P x => (he _ x).trans (hf₀ P x)⟩

end ArithmeticGeometry_3

end AbelianSetting_1
