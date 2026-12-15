import P.InjectiveSubstitutionDegreeBound_M21575
import P.WeightedProductBound_M39788
import P.ExistsAuxiliaryOfOrbitApproximation_M55780
import P.RationalMatrixBound_M01284
import P.MemPeriodLatticeIff_M06372
import P.EvalSmulOfHomogeneousTernary_M82021

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K NumberFieldPolynomials_6 plane_point_data MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → FiniteRelationWitnesses (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → FiniteRelationWitnesses (Fin g) N}

theorem matrix_condition_of_even_level (N₀ : N ≠ 0) (hN : Even N) : level_dimension_condition g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : FiniteRelationWitnesses (Fin g) 2) : field_range_le_of_ratios_generate (s ∘ b.1, s ∘ b.2) = field_range_le_of_ratios_generate b := by ext <;> simp [field_range_le_of_ratios_generate, s, mul_div_mul_right _ _ m₁]
  refine matrix_condition_at_two g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, valuation_comparison_of_linear_forms, Matrix.of_apply, e])

variable (N Ω f) in
def SeparatedBasisData : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (exi_109 N Ω a ∘ f) Q = 0) → Q = 0

theorem exists_separated_basis (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, SeparatedBasisData N Ω f :=
  homogeneous_tangent_relation (p := exi_109 N Ω) (valuation_comparison_of_linear_forms N Ω) (coordinate_condition_of_period_support h hN id) (fun n Q => mv_polynomial_property_holds g N n Ω Q h)
    fun a => ne_iff.1 (matrix_condition_of_even_level N₀ hN Ω h a)

variable (N Ω t k) in
def ComputableCoordinatePredicates : Prop := ∀ (Q : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (exi_109 N Ω (t l)) Q = 0) → ∀ a, eval (exi_109 N Ω a) Q = 0

theorem ComputableCoordinatePredicates.exists_specialization_equations (dense : ComputableCoordinatePredicates N k Ω t) (hk : polynomial_level_bound g N ≤ k) (h : Adj_101 Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : SeparatedBasisData N Ω f) (hx : ∀ l, is_etale_polynomial_presentation i (x l) (exi_109 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : FiniteRelationWitnesses (Fin g) N → (Fin (polynomial_level_bound g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ genus_level_degree_bound g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (exi_109 N Ω a) (map i (exists_local_hypersurface_presentation f b (ρ b))) = 0) ∧
          ∃ a, eval (exi_109 N Ω a) (pderiv b (map i (exists_local_hypersurface_presentation f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : FiniteRelationWitnesses (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ wed_100 using fun b => exists_auxiliary_of_orbit_approximation h hN N₀ (E b)
  rw [genus_level_degree_bound]
  generalize polynomial_level_bound g N = d at *
  choose R hR hw hs using fun b =>
    homogeneous_polynomial_vanishing (coordinate_condition_of_period_support h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (wed_100 b)
  choose ρ h_loc_7310 rho_eq_of_mem_level_two h_loc_2488 h_loc_8961 using fun b => height_bound_of_dense_specializations i (q := fun a => exi_109 N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (local_polynomial_homogeneous (f := f) b u)
      simp only [exists_local_hypersurface_presentation, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((log_height_prod_le_sum ρ h_loc_2488).trans (Finset.sum_le_sum fun b _ => h_loc_8961 b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (exists_local_hypersurface_presentation f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [exists_local_hypersurface_presentation, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, eval_pderiv_rename_option hb]
    exact ⟨h_loc_7310 b, rho_eq_of_mem_level_two b⟩

theorem ComputableCoordinatePredicates.exists_linear_map_of_period_uniformization (dense : ComputableCoordinatePredicates N k Ω t) (h : Adj_101 Ω) (hN : Even N) (free : SeparatedBasisData N Ω f)
    (hx : ∀ l, is_etale_polynomial_presentation i (x l) (exi_109 N Ω (t l))) {D : MvPolynomial (FiniteRelationWitnesses (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (exi_109 N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    NumberFieldPolynomials_6.point_set_condition r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine block_polynomial_condition.block_vanishing_transfer (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := generic_point_eval_ne_zero h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).hom_103 (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def separated_basis_degree_bound (g N r : ℕ) : ℕ := projective_weight (genus_level_degree_bound g N) g N + r * N ^ (2 * g) + r + genus_level_degree_bound g N + 1

def polynomial_complexity_bound_of_sequence (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (separated_basis_degree_bound g N r) + (N ^ (2 * g) + 1) * polynomial_level_bound g N

def number_field_polynomial_degree_bound (g N : ℕ) : ℕ := (projective_weight (genus_level_degree_bound g N) g N + 1) * genus_level_degree_bound g N + 1

theorem ComputableCoordinatePredicates.adjoint_orbit_approximation_bound_1 {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : ComputableCoordinatePredicates N (polynomial_complexity_bound_of_sequence e g N r) Ω t)
    (pow_dvd_of_mem_sup_span : pad_100 F e s) (hτ : ∀ m < bound e (separated_basis_degree_bound g N r), s m ≤ τ) (local_exponent_sum_sub_correction : tangent_log_height_inequality g N c) (h : Adj_101 Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, is_etale_polynomial_presentation i (x l) (exi_109 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : FiniteRelationWitnesses (Fin g) N → F} (hy : is_etale_polynomial_presentation i y (theta_coefficient N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ number_field_polynomial_degree_bound g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := exists_separated_basis h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.exists_specialization_equations (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : polynomial_level_bound g N ≤ genus_level_degree_bound g N := Nat.le_add_left _ _
  rw [polynomial_complexity_bound_of_sequence] at dense
  generalize polynomial_level_bound g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have int_109 : Fintype.card (FiniteRelationWitnesses (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ projective_weight (genus_level_degree_bound g N) g N := by
    rw [Fintype.card_prod, card_relation_witnesses, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := local_polynomial_homogeneous (f := f) b (ρ b)
  have main := nonsingular_coordinate_point_bound (n := separated_basis_degree_bound g N r) (r := r) (R := exists_universal_chart_overlap d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) pow_dvd_of_mem_sup_span inj (by rw [card_relation_witnesses, separated_basis_degree_bound]; omega) (by rw [separated_basis_degree_bound]; omega)
    (fun b _ => projective_chart_condition (by rw [separated_basis_degree_bound]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).hom_103 (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [chart_eval_eq_local_presentation]
      refine ⟨nonsingular_local_coordinates z, low l, fun v wed_100 => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := hypersurface_derivative_relation i hκ z wed_100 (valuation_comparison_of_linear_forms N Ω (t l)) fun b hb j => by
        rw [← q, ← map_hypersurface_presentation]
        exact mv_polynomial_property_holds g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := local_exponent_sum_sub_correction F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => matrix_condition_of_even_level N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.exists_linear_map_of_period_uniformization h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (exists_local_hypersurface_presentation f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((coordinate_condition_of_period_support h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← card_relation_witnesses]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 int_109) 1) hz (logHeight_nonneg _) (by positivity)
  rw [number_field_polynomial_degree_bound]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end NumberFieldEmbeddings_1
