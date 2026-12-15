import P.WeightedIrreducibilityBounds_M55354
import P.BracketQuadraticFormLe_M91966
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints_1.PolynomialSpecialization_10
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22

section differential_membership_iff
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def associated_submodule (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def maximal_valuation_difference (o : κ) : Prop := ∃ z q, associated_submodule P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def has_prescribed_valuation_weights_1 (o : κ) : Prop := ∀ z q, associated_submodule P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def bounded_span_condition (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def has_prime_valuation_power_bound : Prop := ∀ z c q, associated_submodule P A z c q → bounded_span_condition F c q
def Adj_100 (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def WeightedColumnData (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, Adj_100 F c q w → (∀ j, w (J j) = 0) → w = 0
def coordinate_valuation_1 (n : ℕ) : Prop := ∀ c q, bounded_span_condition F c q → WeightedColumnData F n c q
def residue_comparison_index_condition (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ maximal_valuation_difference P A Q o ∧ has_prescribed_valuation_weights_1 P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ has_prime_valuation_power_bound P A F ∧ coordinate_valuation_1 F n
def indexed_polynomial_parameter_condition (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ residue_comparison_index_condition P A ν b n o
end differential_membership_iff

theorem mem_residue_set_iff_conjugate (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, indexed_polynomial_parameter_condition P (Fin b) b n (0 : Fin (M + 1))) ↔ RationalSymplecticTransport b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, add_le_mul_add_div, mul_pow_add_sq_le⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, add_le_mul_add_div,
      fun c q h => (mul_pow_add_sq_le c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, add_le_mul_add_div,
      fun c q h => (mul_pow_add_sq_le c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def InseparableResidueComparison (Γ : BoundedCoefficientFamily) {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : BoundedCoefficientFamily} {ι κ ν : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] [∀ a, period_endomorphism_algebra (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem coordinate_field_of_hypersurface_presentation {Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} (μ : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ A) {j : ∀ x, κ (σ x)} (hj : IsHypersurfacePresentation Δ j) :
    complex_coordinate_families_condition Δ fun x => A (σ x) (j x) := by
  have m := reindex_sigma_of_admissible K μ hj
  unfold InseparableResidueComparison at h
  have a := filtered_coefficient_height_estimate K m h
  exact a
theorem inseparable_comparison_comp {Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} (μ : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ A) : InseparableResidueComparison Δ fun x => A (σ x) := by
  have m := exists_computable_bound K μ (m768693 K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := hypersurface_sigma_snd K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := coordinate_field_of_hypersurface_presentation K m h d
  exact a
theorem small_conjugates_bound (h : InseparableResidueComparison Γ A) (hc : IsHypersurfacePresentation Γ c) : complex_coordinate_families_condition Γ fun a => A a (c a) := coordinate_field_of_hypersurface_presentation K (differential_lie_comparison_id K) h hc
theorem definable_of_residue_comparison (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (hb : GeometricallyPrimeLinearPresentation Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, InseparableResidueComparison Δ A → DefinableFormula Δ fun x => Φ (σ x) (A x)) :
    DefinableFormula Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := self_adjoint_projection_pi K (self_adjoint_projection_option K t) hb
  have e := ((K.cont_diff_and_polynomial_of_linear_generators Γ ι t).1 b hb).1
  refine symplectic_similitude_restriction (definable_exists_3 K y t' (Φ := fun a x => Φ a fun j => coefficient_ratio_formula (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => coefficient_ratio_formula (x u j)) ?_
    have m := m768693 K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := exists_computable_bound K μ m
    have d := hypersurface_sigma_snd K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := representation_reindex K m hx
    have r := coordinate_condition_of_presentation K x₁ d
    have t₁ := lie_projection_bound_mono K M t
    have b₁ := mul_le_small_rpow K M hb
    have a := coefficient_ratio_field_condition K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem associated_submodule_formula (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (hP : complex_coordinate_families_condition Γ P) (hA : InseparableResidueComparison Γ A) (hz : complex_coordinate_condition Γ z) (hc : IsHypersurfacePresentation Γ c) (hq : complex_coordinate_condition Γ q) :
    DefinableFormula Γ fun a => associated_submodule (P a) (A a) (z a) (c a) (q a) := by
  have a1 := tendsto_padic_of_pow_dvd_sub K (is_term_eval K t hP hz)
  have e := is_term_eval K t (small_conjugates_bound K hA hc) hz
  have a2 := o153732 K (tendsto_padic_of_pow_dvd_sub K e)
  have a3 := definable_forall_of_hypersurface_presentations K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := coordinate_field_condition_matrix K μ e
    have q₁ := is_term_of_hypersurface K μ hq hi
    have p := coordinate_field_of_hypersurface_presentation K μ hA hi
    have t₁ := lie_projection_bound_mono K μ t
    have z₁ := valuation_nat_eq_one_of_comap_eq K μ hz
    have a := definable_formula_eq K (is_term_mul K e₁ q₁) (is_term_eval K t₁ p z₁)
    exact a
  have a := ana_103 K a1 (ana_103 K a2 a3)
  exact a
theorem definable_maximal_valuation_difference (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (hP : complex_coordinate_families_condition Γ P) (hA : InseparableResidueComparison Γ A) (hQ : InseparableResidueComparison Γ Q) (hc : IsHypersurfacePresentation Γ c) :
    DefinableFormula Γ fun a => maximal_valuation_difference (P a) (A a) (Q a) (c a) := by
  have q0 := small_conjugates_bound K hQ (hypersurface_presentation_none K (Γ := Γ) (ι := ι))
  refine mem_of_determinant_product_equations K t (Φ := fun a z => ∃ q, associated_submodule (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := lie_projection_bound_mono K μ t'
  refine mem_of_determinant_product_equations K y (Φ := fun u q => associated_submodule (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := exists_computable_bound K μ μ'
  have t₁ := lie_projection_bound_mono K M t
  have t₂ := lie_projection_bound_mono K M t'
  have P₁ := filtered_coefficient_height_estimate K M hP
  have A₁ := inseparable_comparison_comp K M hA
  have z₁ := valuation_nat_eq_one_of_comap_eq K μ' hz
  have c₁ := hypersurface_presentation_reindex K M hc
  have q₁ := filtered_coefficient_height_estimate K M q0
  have a1 := associated_submodule_formula K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := definable_forall_of_hypersurface_presentations K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_of_hypersurface K m hq hi))
    exact a
  have a3 := o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_eval K t₂ q₁ hq))
  have a := ana_103 K a1 (ana_103 K a2 a3)
  exact a
theorem definable_prescribed_valuation_weights (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (hP : complex_coordinate_families_condition Γ P) (hA : InseparableResidueComparison Γ A) (hQ : InseparableResidueComparison Γ Q) (hc : IsHypersurfacePresentation Γ c) :
    DefinableFormula Γ fun a => has_prescribed_valuation_weights_1 (P a) (A a) (Q a) (c a) := by
  have q0 := small_conjugates_bound K hQ (hypersurface_presentation_none K (Γ := Γ) (ι := ι))
  refine definable_forall_complex_coordinates K t (Φ := fun a z => ∀ q, associated_submodule (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := lie_projection_bound_mono K μ t'
  refine definable_forall_complex_coordinates K y (Φ := fun u q => associated_submodule (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := exists_computable_bound K μ μ'
  have t₁ := lie_projection_bound_mono K M t
  have t₂ := lie_projection_bound_mono K M t'
  have P₁ := filtered_coefficient_height_estimate K M hP
  have A₁ := inseparable_comparison_comp K M hA
  have Q₁ := inseparable_comparison_comp K M hQ
  have z₁ := valuation_nat_eq_one_of_comap_eq K μ' hz
  have c₁ := hypersurface_presentation_reindex K M hc
  have q₁ := filtered_coefficient_height_estimate K M q0
  have a1 := associated_submodule_formula K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := is_term_eval K t₂ q₁ hq
  have a2 := definable_forall_of_hypersurface_presentations K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := hypersurface_presentation_some K hi
    have p := coordinate_field_of_hypersurface_presentation K m Q₁ s
    have t₃ := lie_projection_bound_mono K m t₂
    have q₂ := valuation_nat_eq_one_of_comap_eq K m hq
    have e₁ := is_term_eval K t₃ p q₂
    have e₂ := is_term_of_hypersurface K m z₁ hi
    have e₃ := coordinate_field_condition_matrix K m e
    have a := definable_formula_eq K e₁ (is_term_mul K e₂ e₃)
    exact a
  have a := res_100 K a1 a2
  exact a
theorem definable_bounded_span_condition (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hF : InseparableResidueComparison Γ F) (hc : IsHypersurfacePresentation Γ c) (hq : complex_coordinate_condition Γ q) : DefinableFormula Γ fun a => bounded_span_condition (F a) (c a) (q a) :=
  definable_forall_of_hypersurface_presentations K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := hypersurface_presentation_reindex K μ hc
    have d := hypersurface_presentation_pair K c₁ hl
    have p := coordinate_field_of_hypersurface_presentation K μ hF d
    have t₁ := lie_projection_bound_mono K μ t'
    have q₁ := valuation_nat_eq_one_of_comap_eq K μ hq
    have a := tendsto_padic_of_pow_dvd_sub K (is_term_eval K t₁ p q₁)
    exact a
theorem definable_local_coordinate_bound (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hP : complex_coordinate_families_condition Γ P) (hA : InseparableResidueComparison Γ A) (hF : InseparableResidueComparison Γ F) :
    DefinableFormula Γ fun a => has_prime_valuation_power_bound (P a) (A a) (F a) := by
  refine definable_forall_complex_coordinates K t (Φ := fun a z => ∀ c q, associated_submodule (P a) (A a) z c q → bounded_span_condition (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := lie_projection_bound_mono K m₁ t'
  refine definable_forall_of_hypersurface_presentations K y₁ (Φ := fun u c => ∀ q, associated_submodule (P (σ₁ u)) (A (σ₁ u)) (z u) c q → bounded_span_condition (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := lie_projection_bound_mono K m₂ y₁
  refine definable_forall_complex_coordinates K y₂ (Φ := fun u q => associated_submodule (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → bounded_span_condition (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := exists_computable_bound K m₂ m₃
  have M := exists_computable_bound K m₁ M₂
  have t₁ := lie_projection_bound_mono K M t
  have t₂ := lie_projection_bound_mono K M t'
  have t₃ := lie_projection_bound_mono K M t''
  have P₁ := filtered_coefficient_height_estimate K M hP
  have A₁ := inseparable_comparison_comp K M hA
  have F₁ := inseparable_comparison_comp K M hF
  have z₁ := valuation_nat_eq_one_of_comap_eq K M₂ hz
  have c₁ := hypersurface_presentation_reindex K m₃ hc
  have a1 := associated_submodule_formula K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := definable_bounded_span_condition K t₂ t₃ F₁ c₁ hq
  have a := res_100 K a1 a2
  exact a
theorem definable_adjoint_kernel_conditions (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hF : InseparableResidueComparison Γ F) (hc : IsHypersurfacePresentation Γ c) (hq : complex_coordinate_condition Γ q) (hw : complex_coordinate_condition Γ w) :
    DefinableFormula Γ fun a => Adj_100 (F a) (c a) (q a) (w a) :=
  definable_forall_of_hypersurface_presentations K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := hypersurface_presentation_reindex K μ hc
    have d := hypersurface_presentation_pair K c₁ hl
    have p := coordinate_field_of_hypersurface_presentation K μ hF d
    have t₁ := lie_projection_bound_mono K μ t'
    have s := is_term_finite_sum K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := exists_computable_bound K μ μ'
      have t₂ := lie_projection_bound_mono K M t'
      have p₂ := filtered_coefficient_height_estimate K μ' p
      have p₃ := coordinate_field_condition_pderiv K t₂ p₂ hi
      have q₂ := valuation_nat_eq_one_of_comap_eq K M hq
      have e₁ := is_term_of_hypersurface K M hw hi
      have a := is_term_mul K e₁ (is_term_eval K t₂ p₃ q₂)
      exact a
    have a := tendsto_padic_of_pow_dvd_sub K s
    exact a
theorem definable_weighted_column_data (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hn : GeometricallyPrimeLinearPresentation Γ n) (hF : InseparableResidueComparison Γ F) (hc : IsHypersurfacePresentation Γ c) (hq : complex_coordinate_condition Γ q) :
    DefinableFormula Γ fun a => WeightedColumnData (F a) (n a) (c a) (q a) := by
  have y := self_adjoint_projection_pi K t' hn
  refine definable_exists K y (Φ := fun a J => ∀ w : κ a → ℂ, Adj_100 (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J blo_104 => ?_
  have y₁ := lie_projection_bound_mono K μ t'
  refine definable_forall_complex_coordinates K y₁ (Φ := fun u w => Adj_100 (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := exists_computable_bound K μ μ'
  have t₂ := lie_projection_bound_mono K M t'
  have t₃ := lie_projection_bound_mono K M t''
  have F₁ := inseparable_comparison_comp K M hF
  have c₁ := hypersurface_presentation_reindex K M hc
  have q₁ := valuation_nat_eq_one_of_comap_eq K M hq
  have J₁ := hypersurface_presentation_reindex K μ' blo_104
  have n₁ := self_adjoint_of_geometrically_prime K (mul_le_small_rpow K M hn)
  have a1 := definable_adjoint_kernel_conditions K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := definable_forall_of_hypersurface_presentations K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := hypersurface_presentation_reindex K m J₁
    have d := hypersurface_apply K J₂ hj
    have a := tendsto_padic_of_pow_dvd_sub K (is_term_of_hypersurface K m hw d)
    exact a
  have a3 := definable_coordinate_eq_zero K t₂ hw
  have a := res_100 K a1 (res_100 K a2 a3)
  exact a
theorem definable_coordinate_valuation (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hn : GeometricallyPrimeLinearPresentation Γ n) (hF : InseparableResidueComparison Γ F) : DefinableFormula Γ fun a => coordinate_valuation_1 (F a) (n a) := by
  refine definable_forall_of_hypersurface_presentations K t' (Φ := fun a c => ∀ q, bounded_span_condition (F a) c q → WeightedColumnData (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := lie_projection_bound_mono K μ t'
  refine definable_forall_complex_coordinates K y (Φ := fun u q => bounded_span_condition (F (σ u)) (c u) q → WeightedColumnData (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := exists_computable_bound K μ μ'
  have t₂ := lie_projection_bound_mono K M t'
  have t₃ := lie_projection_bound_mono K M t''
  have F₁ := inseparable_comparison_comp K M hF
  have c₁ := hypersurface_presentation_reindex K μ' hc
  have n₁ := mul_le_small_rpow K M hn
  have a1 := definable_bounded_span_condition K t₂ t₃ F₁ c₁ hq
  have a2 := definable_weighted_column_data K t₂ t₃ n₁ F₁ c₁ hq
  have a := res_100 K a1 a2
  exact a
theorem definable_polynomial_index (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hb : GeometricallyPrimeLinearPresentation Γ b) (hn : GeometricallyPrimeLinearPresentation Γ n) (hP : complex_coordinate_families_condition Γ P) (hA : InseparableResidueComparison Γ A) (hc : IsHypersurfacePresentation Γ c) :
    DefinableFormula Γ fun a => residue_comparison_index_condition (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := self_adjoint_projection_option K t
  have p := self_adjoint_projection_prod K t' t''
  have a1 := definable_of_residue_comparison K t' o hb (Φ := fun a Q => maximal_valuation_difference (P a) (A a) Q (c a) ∧ has_prescribed_valuation_weights_1 (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := lie_projection_bound_mono K μ t
    have t₂ := lie_projection_bound_mono K μ t'
    have P₁ := filtered_coefficient_height_estimate K μ hP
    have A₁ := inseparable_comparison_comp K μ hA
    have c₁ := hypersurface_presentation_reindex K μ hc
    have evr_100 := definable_maximal_valuation_difference K t₁ t₂ P₁ A₁ hQ c₁
    have blm_100 := definable_prescribed_valuation_weights K t₁ t₂ P₁ A₁ hQ c₁
    have a := ana_103 K evr_100 blm_100
    exact a
  have a2 := definable_of_residue_comparison K t' p hb (Φ := fun a F => has_prime_valuation_power_bound (P a) (A a) F ∧ coordinate_valuation_1 F (n a)) fun Δ σ μ F hF => by
    have t₁ := lie_projection_bound_mono K μ t
    have t₂ := lie_projection_bound_mono K μ t'
    have t₃ := lie_projection_bound_mono K μ t''
    have P₁ := filtered_coefficient_height_estimate K μ hP
    have A₁ := inseparable_comparison_comp K μ hA
    have n₁ := mul_le_small_rpow K μ hn
    have evr_100 := definable_local_coordinate_bound K t₁ t₂ t₃ P₁ A₁ hF
    have blm_100 := definable_coordinate_valuation K t₂ t₃ n₁ hF
    have a := ana_103 K evr_100 blm_100
    exact a
  have a := ana_103 K a1 a2
  exact a
theorem definable_polynomial_parameter (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (t'' : SelfAdjointLieProjection Γ ν) (hb : GeometricallyPrimeLinearPresentation Γ b) (hn : GeometricallyPrimeLinearPresentation Γ n) (hP : complex_coordinate_families_condition Γ P) (hc : IsHypersurfacePresentation Γ c) :
    DefinableFormula Γ fun a => indexed_polynomial_parameter_condition (P a) (ν a) (b a) (n a) (c a) :=
  definable_of_residue_comparison K t t' hb (Φ := fun a A => residue_comparison_index_condition (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := lie_projection_bound_mono K μ t
    have t₂ := lie_projection_bound_mono K μ t'
    have t₃ := lie_projection_bound_mono K μ t''
    have b₁ := mul_le_small_rpow K μ hb
    have n₁ := mul_le_small_rpow K μ hn
    have P₁ := filtered_coefficient_height_estimate K μ hP
    have c₁ := hypersurface_presentation_reindex K μ hc
    have a := definable_polynomial_index K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end UniformPoints_1.PolynomialSpecialization_10

open estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22 in
theorem UniformPoints_1.PolynomialSpecialization_10.uniform_points_of_normal_level_1 (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : UniformPoints_1.valuation_extension_hypothesis_20 := by
  intro Γ b n P hb hn hP
  have t := fif_100 K hn
  have a1 := ((K.cont_diff_and_polynomial_of_linear_generators Γ _ t).2 P hP).2.2
  have a2 := exists_scale_matrix_representation K hb (Φ := fun a M => UniformPoints_1.PolynomialSpecialization_10.indexed_polynomial_parameter_condition (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := lie_projection_bound_mono K μ t
    have t₂ := fif_100 K hM
    have b₁ := mul_le_small_rpow K μ hb
    have t₃ := self_adjoint_of_geometrically_prime K b₁
    have n₁ := mul_le_small_rpow K μ hn
    have P₁ := filtered_coefficient_height_estimate K μ hP
    have z : IsHypersurfacePresentation Δ fun u => (0 : Fin (M u + 1)) := (presentation_iff_geometry_fst K).2 (algebraic_relation_of_cofinite_specializations 0)
    have a := UniformPoints_1.PolynomialSpecialization_10.definable_polynomial_parameter K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := res_100 K a1 (symplectic_similitude_restriction a2 fun a => UniformPoints_1.PolynomialSpecialization_10.mem_residue_set_iff_conjugate (b a) (n a) (P a))
  exact a
