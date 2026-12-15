import Mathlib
import P.EquivariantDomainMap_M94474
import P.ExistsIntermediateFieldWithIndepGenera_M30787
import P.HomogeneousIffEvalSmul_M68850
import P.DerivEqSumOfWeightedSum_M94134
import P.SmoothMollifierCommutatorDerivBound_M64874

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix Filter Topology
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)

theorem exists_matrix_representative {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {C : D.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.norm_kronecker_eq_mul 3, o.mat γ = inv_height_bound_iff_mul_mem β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.norm_kronecker_eq_mul γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : IsHypersurfacePresentation} {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
def real_complex_coordinate_relation (y : complex_coordinate_condition D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem real_complex_coordinate_relation.add (h : real_complex_coordinate_relation μ y a z) (h' : real_complex_coordinate_relation μ y a' z') : real_complex_coordinate_relation μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem real_complex_coordinate_relation.mul (h : real_complex_coordinate_relation μ y a z) (h' : real_complex_coordinate_relation μ y a' z') : real_complex_coordinate_relation μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem real_complex_coordinate_relation.const (z : ℂ) : real_complex_coordinate_relation μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem real_complex_coordinate_relation.exists_bounded_local_ideal_expansion : real_complex_coordinate_relation μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ real_complex_coordinate_relation.const hy 0
theorem real_complex_coordinate_relation.tendsto_of_flat_valuation_transfer : real_complex_coordinate_relation μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ real_complex_coordinate_relation.const hy 1
theorem real_complex_coordinate_relation.smul (s : ℂ) (h : real_complex_coordinate_relation μ y a z) : real_complex_coordinate_relation μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (real_complex_coordinate_relation.const hy s).mul hy h
theorem real_complex_coordinate_relation.exi_106 (h : real_complex_coordinate_relation μ y a z) : real_complex_coordinate_relation μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem real_complex_coordinate_relation.eval_ne_zero_iff_eventually (h : real_complex_coordinate_relation μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (real_complex_coordinate_relation.exists_bounded_local_ideal_expansion hy).2)
theorem real_complex_coordinate_relation.exi_104 (h : real_complex_coordinate_relation μ y a z) (hz : z ≠ 0) : real_complex_coordinate_relation μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : real_complex_coordinate_relation μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.eval_ne_zero_iff_eventually hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (real_complex_coordinate_relation.tendsto_of_flat_valuation_transfer hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem real_complex_coordinate_relation.pol_100 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, real_complex_coordinate_relation μ y (a i) (z i)) (s : Finset ι) :
    real_complex_coordinate_relation μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using real_complex_coordinate_relation.exists_bounded_local_ideal_expansion hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem coordinate_relation_unique (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, real_complex_coordinate_relation μ x a z ∧ real_complex_coordinate_relation μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, real_complex_coordinate_relation μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.exi_106 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D)
def coordinate_function (F : T.R) : complex_coordinate_condition D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem coordinate_function_mul (F G : T.R) (y : complex_coordinate_condition D.n ℝ) : coordinate_function o (F * G) y = coordinate_function o F y * coordinate_function o G y := map_mul _ _ _
theorem coordinate_function_add (F G : T.R) (y : complex_coordinate_condition D.n ℝ) : coordinate_function o (F + G) y = coordinate_function o F y + coordinate_function o G y := map_add _ _ _
theorem coordinate_function_one (y : complex_coordinate_condition D.n ℝ) : coordinate_function o 1 y = 1 := map_one _
theorem coordinate_function_mem_pullback {j : ℕ} {F : T.R} (hF : T.ideal_tuple_condition j F) : coordinate_function o F ∈ D.affine_pullback_mem := by
  obtain ⟨A, hA, hf⟩ := T.exists_finite_valuation_neighborhood F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.exists_valuation_comparison_family M j (coordinate_function o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [coordinate_function]⟩).1
theorem projection_mem_domain_1 (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem section_projection_eq_unit_smul (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (projection_mem_domain_1 o x)).1.symm
theorem exists_common_projective_scalar (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.ideal_tuple_condition j' F' →
    coordinate_function o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := section_projection_eq_unit_smul o x
  exact ⟨s, fun {j'} {F'} h => by rw [coordinate_function, e]; exact h s x⟩
theorem ideal_tuple_one_2 : T.ideal_tuple_condition 0 (1 : T.R) := fun s x => by simp
theorem ideal_tuple_condition_zero (j : ℕ) : T.ideal_tuple_condition j (0 : T.R) := fun s x => by simp
theorem ideal_tuple_condition_mul_4 {j j' : ℕ} {F G : T.R} (hF : T.ideal_tuple_condition j F) (hG : T.ideal_tuple_condition j' G) : T.ideal_tuple_condition (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem ideal_tuple_condition_add_1 {j : ℕ} {F G : T.R} (hF : T.ideal_tuple_condition j F) (hG : T.ideal_tuple_condition j G) : T.ideal_tuple_condition j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem exists_evaluation_ne_zero {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff Alg_100).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
def weighted_comparison (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, coordinate_function o g y ≠ 0 → real_complex_coordinate_relation μ y b (coordinate_function o f y / coordinate_function o g y)
variable {o μ}
theorem eventually_coordinate_ne_zero (μ : HolomorphicCoordinatePair K) {j : ℕ} {G : T.R} (hG : T.ideal_tuple_condition j G) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (h : coordinate_function o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, coordinate_function o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.valuation_eval_degree_bound _ (coordinate_function_mem_pullback o hG) _ (coordinate_function_mem_pullback o ideal_tuple_one_2)
  have ev : ∀ x ∈ D.X, real_complex_coordinate_relation μ x c (coordinate_function o G x) := fun x hx => by
    have := hc x hx (by rw [coordinate_function_one]; exact one_ne_zero)
    exact ⟨this.1, by simpa [coordinate_function_one] using this.2⟩
  have m := (ev y hy).exi_104 hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : real_complex_coordinate_relation μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).eval_ne_zero_iff_eventually hy h)] at p
  exact one_ne_zero (p.2.symm.trans (real_complex_coordinate_relation.tendsto_of_flat_valuation_transfer hX).2).symm
theorem exists_nonzero_coordinate_value {j : ℕ} {G : T.R} (hG : T.ideal_tuple_condition j G) (h : G ≠ 0) : ∃ y ∈ D.X, coordinate_function o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_evaluation_ne_zero h
  obtain ⟨s, hs⟩ := exists_common_projective_scalar o x
  exact ⟨o.pr x, projection_mem_domain_1 o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem fraction_value_unique {j j' : ℕ} {f g f' g' : T.R} (hg : T.ideal_tuple_condition j g) (hg' : T.ideal_tuple_condition j' g') (symmetric_shear_conjugation : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : weighted_comparison o μ f g b) (hb' : weighted_comparison o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, eva_108⟩ := exists_nonzero_coordinate_value (ideal_tuple_condition_mul_4 hg hg') symmetric_shear_conjugation
  refine coordinate_relation_unique hy ?_
  filter_upwards [eventually_coordinate_ne_zero μ (ideal_tuple_condition_mul_4 hg hg') hy eva_108, self_mem_nhdsWithin] with x hx hX
  rw [coordinate_function_mul] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : coordinate_function o f' x / coordinate_function o g' x = coordinate_function o f x / coordinate_function o g x := by
    rw [div_eq_div_iff h2 h1, ← coordinate_function_mul, ← coordinate_function_mul, e]
  rwa [v] at this
theorem exists_coordinate_dependence_bound {j j' : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition j' g) : ∃ b, weighted_comparison o μ f g b := by
  obtain ⟨b, hb⟩ := μ.valuation_eval_degree_bound _ (coordinate_function_mem_pullback o hf) _ (coordinate_function_mem_pullback o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
def differential_pair_condition (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.ideal_tuple_condition j f ∧ T.ideal_tuple_condition j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem embedding_ne_zero {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem exists_fraction_presentation (a : T.F) : ∃ j f g, differential_pair_condition a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self _ a)
  by_cases symmetric_shear_conjugation : g = 0
  · refine ⟨0, 0, 1, ideal_tuple_condition_zero 0, ideal_tuple_one_2, one_ne_zero, ?_⟩
    rw [e, symmetric_shear_conjugation]; simp
  · exact ⟨j, f, g, hf, hg, symmetric_shear_conjugation, e⟩
theorem fraction_cross_mul_eq {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : differential_pair_condition a j f g) (r' : differential_pair_condition a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (embedding_ne_zero r.2.2.1) (embedding_ne_zero r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem represents_one : differential_pair_condition (1 : T.F) 0 1 1 := ⟨ideal_tuple_one_2, ideal_tuple_one_2, one_ne_zero, by simp⟩
theorem represents_zero : differential_pair_condition (0 : T.F) 0 0 1 := ⟨ideal_tuple_condition_zero 0, ideal_tuple_one_2, one_ne_zero, by simp⟩
theorem represents_mul {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : differential_pair_condition a j f g) (r' : differential_pair_condition a' j' f' g') :
    differential_pair_condition (a * a') (j + j') (f * f') (g * g') :=
  ⟨ideal_tuple_condition_mul_4 r.1 r'.1, ideal_tuple_condition_mul_4 r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem represents_add {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : differential_pair_condition a j f g) (r' : differential_pair_condition a' j' f' g') :
    differential_pair_condition (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨ideal_tuple_condition_add_1 (ideal_tuple_condition_mul_4 r.1 r'.2.1) (add_comm j' j ▸ ideal_tuple_condition_mul_4 r'.1 r.2.1), ideal_tuple_condition_mul_4 r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (embedding_ne_zero r.2.2.1) (embedding_ne_zero r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem model_fraction_mul {f g f' g' : T.R} {b b' : μ.M} (hb : weighted_comparison o μ f g b) (hb' : weighted_comparison o μ f' g' b') :
    weighted_comparison o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [coordinate_function_mul] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← coordinate_function_mul, ← coordinate_function_mul] at this
theorem model_fraction_add {f g f' g' : T.R} {b b' : μ.M} (hb : weighted_comparison o μ f g b) (hb' : weighted_comparison o μ f' g' b') :
    weighted_comparison o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [coordinate_function_mul] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [coordinate_function_add, coordinate_function_mul, coordinate_function_mul, coordinate_function_mul]
  convert this using 2 <;> ring
theorem model_fraction_one : weighted_comparison o μ 1 1 1 := fun y hy _ => by rw [coordinate_function_one, div_one]; exact real_complex_coordinate_relation.tendsto_of_flat_valuation_transfer hy
theorem model_fraction_zero : weighted_comparison o μ 0 1 0 := fun y hy _ => by
  rw [coordinate_function_one, div_one, show coordinate_function o 0 y = 0 from map_zero _]; exact real_complex_coordinate_relation.exists_bounded_local_ideal_expansion hy
variable (o μ)
theorem exists_uniform_relation_witness (a : T.F) : ∃ b : μ.M, ∀ j f g, differential_pair_condition a j f g → weighted_comparison o μ f g b := by
  obtain ⟨j, f, g, r⟩ := exists_fraction_presentation a
  obtain ⟨b, hb⟩ := exists_coordinate_dependence_bound (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := exists_coordinate_dependence_bound (o := o) (μ := μ) r'.1 r'.2.1
  rwa [fraction_value_unique r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (fraction_cross_mul_eq r r') hb hb']
def field_model_element (a : T.F) : μ.M := (exists_uniform_relation_witness o μ a).choose
theorem relation_of_field_specialization (a : T.F) {j : ℕ} {f g : T.R} (r : differential_pair_condition a j f g) : weighted_comparison o μ f g (field_model_element o μ a) :=
  (exists_uniform_relation_witness o μ a).choose_spec j f g r
def field_model_hom : T.F →+* μ.M where
  toFun := field_model_element o μ
  map_one' := fraction_value_unique ideal_tuple_one_2 ideal_tuple_one_2 (by simp) rfl (relation_of_field_specialization o μ 1 represents_one) model_fraction_one
  map_zero' := fraction_value_unique ideal_tuple_one_2 ideal_tuple_one_2 (by simp) rfl (relation_of_field_specialization o μ 0 represents_zero) model_fraction_zero
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := exists_fraction_presentation a
    obtain ⟨j', f', g', r'⟩ := exists_fraction_presentation a'
    have r2 := represents_mul r r'
    exact fraction_value_unique r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (relation_of_field_specialization o μ _ r2)
      (model_fraction_mul (relation_of_field_specialization o μ a r) (relation_of_field_specialization o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := exists_fraction_presentation a
    obtain ⟨j', f', g', r'⟩ := exists_fraction_presentation a'
    have r2 := represents_add r r'
    exact fraction_value_unique r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (relation_of_field_specialization o μ _ r2)
      (model_fraction_add (relation_of_field_specialization o μ a r) (relation_of_field_specialization o μ a' r'))
theorem field_model_independence (a : T.F) {j : ℕ} {f g : T.R} (r : differential_pair_condition a j f g) : weighted_comparison o μ f g (field_model_hom o μ a) :=
  relation_of_field_specialization o μ a r
theorem coordinate_relation_of_val {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : real_complex_coordinate_relation μ (o.pr x) (field_model_hom o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have symmetric_shear_conjugation : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : differential_pair_condition a j f g := ⟨hf, hg, symmetric_shear_conjugation, eq_div_of_mul_eq (embedding_ne_zero symmetric_shear_conjugation) e1⟩
  obtain ⟨s, hs⟩ := exists_common_projective_scalar o x
  have hgy : coordinate_function o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := field_model_independence o μ a r _ (projection_mem_domain_1 o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : CompatibleLevelOperators}
theorem ideal_tuple_condition_prod {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.ideal_tuple_condition (j i) (g i)) :
    T.ideal_tuple_condition (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ideal_tuple_one_2
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact ideal_tuple_condition_mul_4 (h i) ih
theorem coefficients_zero_of_independent_evaluations {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent Alg_100 z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span Alg_100 (Set.range F)
  haveI : FiniteDimensional Alg_100 V := FiniteDimensional.span_of_finite Alg_100 (Set.finite_range F)
  let b := Module.finBasis Alg_100 V
  let e : Fin (Module.finrank Alg_100 V) → T.R := fun k => (b k : T.R)
  have h_inj_85 : Function.Injective e := Subtype.val_injective.comp b.injective
  have h_linIndep_70 : LinearIndependent Alg_100 e := b.linearIndependent.map' V.subtype V.ker_subtype
  have h_linIndep_63 : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff h_inj_85 (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff h_inj_85).2 h_linIndep_70))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 h_linIndep_63 (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
theorem eq_zero_of_independent_scalar_sum (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent Alg_100 z)
    (h0 : ∑ i, z i • field_model_hom o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => exists_fraction_presentation (a i)
  set G := ∏ i, g i with h_loc_7129
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with h_loc_13165
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.ideal_tuple_condition (∑ k, j k) G := ideal_tuple_condition_prod _ fun k => (r k).2.1
  have period_function_space : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have eval_extra_variable_mul : ∀ i, differential_pair_condition (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ ideal_tuple_condition_mul_4 (r i).1 (ideal_tuple_condition_prod _ fun k => (r k).2.1), hG, period_function_space, by
      rw [h_loc_7129, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (embedding_ne_zero (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => exists_coordinate_dependence_bound (o := o) (μ := μ) (eval_extra_variable_mul i).1 ideal_tuple_one_2
  have hE : ∀ y ∈ D.X, real_complex_coordinate_relation μ y (∑ i, z i • e i) (∑ i, z i * coordinate_function o (F i) y) := fun y hy => by
    have := real_complex_coordinate_relation.pol_100 hy (fun i => (he i y hy (by rw [coordinate_function_one]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [coordinate_function_one] using this
  obtain ⟨frame_residual, hy0, eva_108⟩ := exists_nonzero_coordinate_value hG period_function_space
  have inverse_matrix_relations : ∑ i, z i • e i = 0 := by
    refine ((μ.hom frame_residual hy0).2.2.2 _ (hE frame_residual hy0).1).2.2.2.2.1 ?_
    filter_upwards [eventually_coordinate_ne_zero μ hG hy0 eva_108, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := real_complex_coordinate_relation.pol_100 hY (fun i => (field_model_independence o μ (a i) (eval_extra_variable_mul i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (coordinate_function o (F i) y / coordinate_function o G y) = 0 := q.2.symm.trans (real_complex_coordinate_relation.exists_bounded_local_ideal_expansion hY).2
    have : ∑ i, z i * coordinate_function o (F i) y = coordinate_function o G y * ∑ i, z i * (coordinate_function o (F i) y / coordinate_function o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have szp_100 : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := exists_common_projective_scalar o x
    have hX := projection_mem_domain_1 o x
    have v := (real_complex_coordinate_relation.exists_bounded_local_ideal_expansion hX).2.symm.trans ((inverse_matrix_relations ▸ hE _ hX).2)
    have e1 : ∑ i, z i * coordinate_function o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (eval_extra_variable_mul i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have fixed_subfield := coefficients_zero_of_independent_evaluations z li F szp_100
  funext i
  have pair_eq_code_of_equality : f i = 0 := (mul_eq_zero.1 (fixed_subfield i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [pair_eq_code_of_equality, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
theorem ordered_iso_of_group_element (g : T.G) : D.OrderedFamilyIso D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem model_fraction_translate (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.ring_lift_compatible (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.ideal_tuple_condition j f)
    (hG : T.ideal_tuple_condition j G) {b : μ.M} (hb : weighted_comparison o μ f G b) : weighted_comparison o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : exists_positive_trace_ratio (o.mat g) *ᵥ y ∈ D.X := (P.bounded_relation_complexity_of_section_coordinate (ordered_iso_of_group_element o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.ideal_tuple_condition j' F → coordinate_function o (T.ρ g⁻¹ F) y * s.1 ^ j' = coordinate_function o F (exists_positive_trace_ratio (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : coordinate_function o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [coordinate_function]; have := T.eval_smul_transform g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, coordinate_function]
    change _ = T.ev (o.sec (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : coordinate_function o G (exists_positive_trace_ratio (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem exists_intertwining_model_action (g : T.G) (π : T.F →+* T.F) (hπ : Int_100 g π) :
    ∃ π', μ.ring_lift_compatible (o.mat g) π' ∧ ∀ a, field_model_hom o μ (π a) = π' (field_model_hom o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.bounded_relation_complexity_of_section_coordinate (ordered_iso_of_group_element o g))
  have pull : μ.ring_lift_compatible (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.encoded_predicate_apply], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := exists_fraction_presentation a
  have can := o.can.1 g⁻¹
  have r' : differential_pair_condition (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [CompatibleLevelOperators.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine fraction_value_unique r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (field_model_independence o μ _ r') ?_
  intro y hy h
  have hy' : exists_positive_trace_ratio (o.mat g) *ᵥ y ∈ D.X := (P.bounded_relation_complexity_of_section_coordinate (ordered_iso_of_group_element o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.ideal_tuple_condition j' F → coordinate_function o (T.ρ g⁻¹ F) y * s.1 ^ j' = coordinate_function o F (exists_positive_trace_ratio (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : coordinate_function o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [coordinate_function]; have := T.eval_smul_transform g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, coordinate_function]
    change _ = T.ev (o.sec (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : coordinate_function o G (exists_positive_trace_ratio (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := field_model_independence o μ a r _ hy' hG'
  have m : π' (field_model_hom o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : IsHypersurfacePresentation}
theorem arithmetic_action_mul_7 (γ δ : matrix_transformation_group D.n) (J : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (γ * δ) J = arithmeticAction_1 γ (arithmeticAction_1 δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [arithmeticAction_1, Units.val_mul, this, mulVec_mulVec]
theorem arithmetic_action_one_8 (J : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (1 : matrix_transformation_group D.n) J = J := by
  simp [arithmeticAction_1]
def arithmetic_subgroup (D : IsHypersurfacePresentation) : Subgroup (matrix_transformation_group D.n) where
  carrier := {γ | real_matrix_condition D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [arithmetic_action_one_8]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : arithmeticAction_1 (γ * δ) = arithmeticAction_1 γ ∘ arithmeticAction_1 δ := funext fun J => arithmetic_action_mul_7 γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ J) = J := fun J => by rw [← arithmetic_action_mul_7, inv_mul_cancel, arithmetic_action_one_8]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' prime_quotient_substitution_relations D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem level_subgroup_le_arithmetic_group {M : ℕ} : D.norm_kronecker_eq_mul M ≤ arithmetic_subgroup D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem adjoint_map_rat_cast (v : complex_coordinate_condition D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem map_int_cast_mul_1 (A B : transform_compatible D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem hom_of_integral_matrix {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : D.Hom D (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 *ᵥ Pi.single i 1) * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [map_int_cast_mul_1, adjoint_map_rat_cast] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : complex_coordinate_condition D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, mulVec, dotProduct, Pi.single_apply]
      have spe_100 : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, spe_100] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have analytic_matrix_criterion : ∀ w : complex_coordinate_condition D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, analytic_matrix_criterion, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, analytic_matrix_criterion, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = arithmeticAction_1 γ y := by
      simp only [arithmeticAction_1]; congr 1 <;> ext i k <;> simp [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
    rw [e]
    have : arithmeticAction_1 γ y ∈ arithmeticAction_1 γ '' prime_quotient_substitution_relations D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
theorem exists_compatible_ring_lift_1 (g : T.G) : ∃ π, μ.ring_lift_compatible (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.bounded_relation_complexity_of_section_coordinate (ordered_iso_of_group_element o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.encoded_predicate_apply], (hp a).2⟩⟩
theorem exists_subgroup_matrix_lift {C : D.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} (hm : Is o 1 C 3 m) {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul 3) :
    ∃ g ∈ m.Γ, o.mat g = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 := by
  have ha : γ ∈ arithmetic_subgroup D := level_subgroup_le_arithmetic_group hγ
  have hb : γ⁻¹ ∈ arithmetic_subgroup D := (arithmetic_subgroup D).inv_mem ha
  have hk : integral_matrix_polynomial_bound.WeightedPullbackData D D 1 (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) := by
    refine ⟨one_pos, hom_of_integral_matrix ha, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ⁻¹.1, hom_of_integral_matrix hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, ← map_int_cast_mul_1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, ← map_int_cast_mul_1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
    · simp [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.norm_kronecker_eq_mul g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem ideal_tuple_condition_pow_3 {d : ℕ} {f : T.R} (h : T.ideal_tuple_condition d f) (j : ℕ) : T.ideal_tuple_condition (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using ideal_tuple_one_2
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact ideal_tuple_condition_mul_4 ih h
theorem exists_element_in_model_span {C : D.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.ring_lift_compatible (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (field_model_hom o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (field_model_hom o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := projection_mem_domain_1 o x
  have hfix : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (arithmeticAction_1 γ x') →
      μ.val (arithmeticAction_1 γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, h_loc_21243⟩ := exists_subgroup_matrix_lift o hm hγ
    obtain ⟨π, hp⟩ := exists_compatible_ring_lift_1 o μ g
    have e : exists_positive_trace_ratio (o.mat g) *ᵥ x' = arithmeticAction_1 γ x' := by
      rw [h_loc_21243]; simp only [arithmeticAction_1]; congr 1 <;> ext i k <;> simp [exists_positive_trace_ratio, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, com_102⟩ := μ.exists_homogeneous_of_bounded_polynomial 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, h_inj_66⟩ := (o.exists_valuation_comparison_family 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, h_le_7478⟩ := (o.exists_valuation_comparison_family 3 j g (by norm_num)).1 hg
  have agree_on_field_of_agree_on_generators : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.norm_kronecker_eq_mul 3, o.mat a' = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 → T.ρ a' H = H) → H ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.norm_kronecker_eq_mul g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨h_ne_zero_319, h_loc_8506⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.homogeneous_system_of_integral_extension fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have h_le_1706 : c0 ≠ 0 := by
      rintro rfl
      have := m.common_positive_degree.2 0 hc0
      simp at this
      exact (ne_of_lt m.common_positive_degree.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h_le_1706
    exact ⟨i, hsupp i hi⟩
  have int_109 : T.ideal_tuple_condition j (m.z h_ne_zero_319 ^ j) := by simpa using ideal_tuple_condition_pow_3 (m.map_zeta_ratio_inv_action h_ne_zero_319) j
  have h_mem_2057 : m.z h_ne_zero_319 ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨h_ne_zero_319, rfl⟩)
  have h_mem_1765 : m.z h_ne_zero_319 ^ j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := fun g' hg' => by rw [map_pow, h_mem_2057 g' hg']
  have hypersurface_coefficients : T.ev x (m.z h_ne_zero_319 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_loc_8506
  have ScaledDerivationConditions : m.z h_ne_zero_319 ^ j ≠ 0 := fun h => hypersurface_coefficients (by rw [h, map_zero])
  have h_loc_14581 : ∀ H, T.ideal_tuple_condition j H → H ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z h_ne_zero_319 ^ j)) ∧ differential_pair_condition b j H (m.z h_ne_zero_319 ^ j) := fun H hH h_loc_6203 => by
    obtain ⟨b, hb⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨j, H, m.z h_ne_zero_319 ^ j, hH, int_109, rfl⟩
    exact ⟨b, ⟨j, H, h_loc_6203, m.z h_ne_zero_319 ^ j, h_mem_1765, hH, int_109, hypersurface_coefficients, by rw [hb]; exact div_mul_cancel₀ _ (embedding_ne_zero ScaledDerivationConditions),
      div_mul_cancel₀ _ hypersurface_coefficients⟩, hH, int_109, ScaledDerivationConditions, hb⟩
  choose bind_map_algebra_map hbF using fun i => h_loc_14581 (F i) (hF i).1 (agree_on_field_of_agree_on_generators (hF i).2)
  choose bG hbG using fun i => h_loc_14581 (G i) (hG i).1 (agree_on_field_of_agree_on_generators (hG i).2)
  have h_loc_2313 : ∀ b, (∃ z, Val m.Γ x b z) →
      field_model_hom o μ b ∈ Submodule.span ℂ (field_model_hom o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have image_mem_span := Submodule.sum_mem (Submodule.span ℂ (field_model_hom o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • field_model_hom o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (h_loc_2313 _ ⟨_, (hbG i).1⟩)
  have complexity_functional_splitting := Submodule.sum_mem (Submodule.span ℂ (field_model_hom o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • field_model_hom o μ (bind_map_algebra_map i)) fun i _ => Submodule.smul_mem _ _ (h_loc_2313 _ ⟨_, (hbF i).1⟩)
  have eval_inv_action : ∀ x' ∈ D.X, coordinate_function o (m.z h_ne_zero_319 ^ j) x' ≠ 0 →
      real_complex_coordinate_relation μ x' (∑ i, c' i • field_model_hom o μ (bG i)) (g x' / coordinate_function o (m.z h_ne_zero_319 ^ j) x') := fun x' hx' hz => by
    have := real_complex_coordinate_relation.pol_100 hx' (fun i => (field_model_independence o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_le_7478 x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / coordinate_function o (m.z h_ne_zero_319 ^ j) x' =
        ∑ i, c' i * (coordinate_function o (G i) x' / coordinate_function o (m.z h_ne_zero_319 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have orbit_sum_eval_bound : ∀ x' ∈ D.X, coordinate_function o (m.z h_ne_zero_319 ^ j) x' ≠ 0 →
      real_complex_coordinate_relation μ x' (∑ i, c i • field_model_hom o μ (bind_map_algebra_map i)) (f x' / coordinate_function o (m.z h_ne_zero_319 ^ j) x') := fun x' hx' hz => by
    have := real_complex_coordinate_relation.pol_100 hx' (fun i => (field_model_independence o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [h_inj_66 x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / coordinate_function o (m.z h_ne_zero_319 ^ j) x' =
        ∑ i, c i * (coordinate_function o (F i) x' / coordinate_function o (m.z h_ne_zero_319 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have coordinate_hermitian_representation : coordinate_function o (m.z h_ne_zero_319 ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_common_projective_scalar o x
    rw [hs int_109]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hypersurface_coefficients
  have e : a * ∑ i, c' i • field_model_hom o μ (bG i) = ∑ i, c i • field_model_hom o μ (bind_map_algebra_map i) := by
    refine coordinate_relation_unique hy ?_
    filter_upwards [eventually_coordinate_ne_zero μ int_109 hy coordinate_hermitian_representation, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX h_loc_23074
    refine ⟨_, real_complex_coordinate_relation.mul hX (⟨h_loc_23074, rfl⟩ : real_complex_coordinate_relation μ x' a (μ.val x' a)) (eval_inv_action x' hX hz), ?_⟩
    convert orbit_sum_eval_bound x' hX hz using 1
    rw [← com_102 x' hX h_loc_23074, mul_div_assoc]
  exact ⟨_, image_mem_span, by rw [(eval_inv_action _ hy coordinate_hermitian_representation).2]; exact div_ne_zero gy coordinate_hermitian_representation, e ▸ complexity_functional_splitting⟩
end

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) {K : analytic_matrix_data.ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K)
theorem exists_matrix_lift {γ : matrix_transformation_group D.n} (ha : γ ∈ arithmetic_subgroup D) : ∃ g, o.mat g = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 := by
  have hb : γ⁻¹ ∈ arithmetic_subgroup D := (arithmetic_subgroup D).inv_mem ha
  have hk : integral_matrix_polynomial_bound.WeightedPullbackData D D 1 (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) := by
    refine ⟨one_pos, hom_of_integral_matrix ha, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ⁻¹.1, hom_of_integral_matrix hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, ← map_int_cast_mul_1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le, ← map_int_cast_mul_1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
    · simp [integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem exists_model_preimage_of_algebraic (q : Alg_100) : ∃ e : T.F, differential_pair_condition e 0 (algebraMap Alg_100 T.R q) 1 ∧ field_model_hom o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨0, algebraMap Alg_100 T.R q, 1, hq, ideal_tuple_one_2, rfl⟩
  have r : differential_pair_condition e 0 (algebraMap Alg_100 T.R q) 1 := ⟨hq, ideal_tuple_one_2, one_ne_zero, he⟩
  refine ⟨e, r, fraction_value_unique ideal_tuple_one_2 ideal_tuple_one_2 (by simp) rfl (field_model_independence o μ e r) fun y hy _ => ?_⟩
  rw [coordinate_function_one, div_one]
  have : coordinate_function o (algebraMap Alg_100 T.R q) y = (q : ℂ) := by simp [coordinate_function]
  rw [this]; exact real_complex_coordinate_relation.const hy _
theorem model_value_action_invariant (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.norm_kronecker_eq_mul N, ∀ x' ∈ D.X, field_model_hom o μ a ∈ μ.O x' →
    field_model_hom o μ a ∈ μ.O (arithmeticAction_1 γ x') → μ.val (arithmeticAction_1 γ x') (field_model_hom o μ a) = μ.val x' (field_model_hom o μ a) := by
  obtain ⟨j, F, G, r⟩ := exists_fraction_presentation a
  obtain ⟨A1, hA1, h1⟩ := T.exists_finite_valuation_neighborhood F
  obtain ⟨A2, hA2, h2⟩ := T.exists_finite_valuation_neighborhood G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' h_loc_21736 _ => ?_⟩
  have h_mem_63 : γ ∈ D.norm_kronecker_eq_mul M := by
    unfold IsHypersurfacePresentation.norm_kronecker_eq_mul at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := exists_matrix_lift o (level_subgroup_le_arithmetic_group hγ)
  have eventually_eq_chart_transition : g ∈ A1 ⊓ A2 := hM' g γ h_mem_63 hg
  have h_mem_1965 : g⁻¹ ∈ A1 ⊓ A2 := inv_mem eventually_eq_chart_transition
  obtain ⟨π', hp⟩ := exists_compatible_ring_lift_1 o μ g
  have q := model_fraction_translate o μ g hp r.1 r.2.1 (field_model_independence o μ a r)
  rw [h1 _ h_mem_1965.1, h2 _ h_mem_1965.2] at q
  have fix : π' (field_model_hom o μ a) = field_model_hom o μ a :=
    fraction_value_unique r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (field_model_independence o μ a r)
  have e : exists_positive_trace_ratio (o.mat g) *ᵥ x' = arithmeticAction_1 γ x' := by
    rw [hg]; simp only [arithmeticAction_1]; congr 1 <;> ext i k <;> simp [exists_positive_trace_ratio, integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le]
  have m1 : π' (field_model_hom o μ a) ∈ μ.O x' := fix.symm ▸ h_loc_21736
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem exists_independent_expansion {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → Alg_100),
    LinearIndependent Alg_100 w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span Alg_100 (Set.range u)
  haveI : FiniteDimensional Alg_100 V := FiniteDimensional.span_of_finite Alg_100 (Set.finite_range u)
  let b := Module.finBasis Alg_100 V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem weighted_minor_sum_comm {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (auxiliary_matrix_minor : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, auxiliary_matrix_minor i k * B i) = P * ∑ i, (∑ k, auxiliary_matrix_minor i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem ideal_tuple_condition_sum_1 {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.ideal_tuple_condition j (h i)) : T.ideal_tuple_condition j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ideal_tuple_condition_zero j
  | cons i s m ih => rw [Finset.sum_cons]; exact ideal_tuple_condition_add_1 (hh i) ih
theorem sum_mul_div_right {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem value_of_model_coordinate_relation {C : D.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : real_complex_coordinate_relation μ (o.pr x) (field_model_hom o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := projection_mem_domain_1 o x
  obtain ⟨N, hN, h3, hfix⟩ := model_value_action_invariant o μ a
  obtain ⟨j, f, g, hf, hg, gy, com_102⟩ := μ.exists_homogeneous_of_bounded_polynomial N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, h_inj_66⟩ := (o.exists_valuation_comparison_family N j f hN).1 hf
  obtain ⟨l', c', G, hG, h_le_7478⟩ := (o.exists_valuation_comparison_family N j g hN).1 hg
  obtain ⟨h_ne_zero_319, h_loc_8506⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.homogeneous_system_of_integral_extension fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have h_le_1706 : c0 ≠ 0 := by
      rintro rfl
      have := m.common_positive_degree.2 0 hc0
      simp at this
      exact (ne_of_lt m.common_positive_degree.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h_le_1706
    exact ⟨i, hsupp i hi⟩
  have int_109 : T.ideal_tuple_condition j (m.z h_ne_zero_319 ^ j) := by simpa using ideal_tuple_condition_pow_3 (m.map_zeta_ratio_inv_action h_ne_zero_319) j
  have hypersurface_coefficients : T.ev x (m.z h_ne_zero_319 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_loc_8506
  have ScaledDerivationConditions : m.z h_ne_zero_319 ^ j ≠ 0 := fun h => hypersurface_coefficients (by rw [h, map_zero])
  have h_loc_14581 : ∀ H, T.ideal_tuple_condition j H → ∃ b : T.F, differential_pair_condition b j H (m.z h_ne_zero_319 ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨j, H, m.z h_ne_zero_319 ^ j, hH, int_109, rfl⟩
    exact ⟨b, hH, int_109, ScaledDerivationConditions, hb⟩
  choose bind_map_algebra_map hbF using fun i => h_loc_14581 (F i) (hF i).1
  choose bG hbG using fun i => h_loc_14581 (G i) (hG i).1
  have eval_inv_action : ∀ x' ∈ D.X, coordinate_function o (m.z h_ne_zero_319 ^ j) x' ≠ 0 →
      real_complex_coordinate_relation μ x' (∑ i, c' i • field_model_hom o μ (bG i)) (g x' / coordinate_function o (m.z h_ne_zero_319 ^ j) x') := fun x' hx' hz => by
    have := real_complex_coordinate_relation.pol_100 hx' (fun i => (field_model_independence o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_le_7478 x' hx', ← sum_mul_div_right]; exact this
  have orbit_sum_eval_bound : ∀ x' ∈ D.X, coordinate_function o (m.z h_ne_zero_319 ^ j) x' ≠ 0 →
      real_complex_coordinate_relation μ x' (∑ i, c i • field_model_hom o μ (bind_map_algebra_map i)) (f x' / coordinate_function o (m.z h_ne_zero_319 ^ j) x') := fun x' hx' hz => by
    have := real_complex_coordinate_relation.pol_100 hx' (fun i => (field_model_independence o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [h_inj_66 x' hx', ← sum_mul_div_right]; exact this
  obtain ⟨s, hs⟩ := exists_common_projective_scalar o x
  have coordinate_hermitian_representation : coordinate_function o (m.z h_ne_zero_319 ^ j) (o.pr x) ≠ 0 := by
    rw [hs int_109]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hypersurface_coefficients
  have differential_lie_comparison_id : field_model_hom o μ a * ∑ i, c' i • field_model_hom o μ (bG i) = ∑ i, c i • field_model_hom o μ (bind_map_algebra_map i) := by
    refine coordinate_relation_unique hy ?_
    filter_upwards [eventually_coordinate_ne_zero μ int_109 hy coordinate_hermitian_representation, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX h_loc_23074
    refine ⟨_, real_complex_coordinate_relation.mul hX (⟨h_loc_23074, rfl⟩ : real_complex_coordinate_relation μ x' (field_model_hom o μ a) (μ.val x' (field_model_hom o μ a))) (eval_inv_action x' hX hz), ?_⟩
    convert orbit_sum_eval_bound x' hX hz using 1
    rw [← com_102 x' hX h_loc_23074, mul_div_assoc]
  obtain ⟨r, w, cf, h_arg_1286, hu⟩ := exists_independent_expansion (Sum.elim c c')
  choose aeval_tower_eq_eval_map normalized_weight_parameter_eq using fun q : Alg_100 => exists_model_preimage_of_algebraic o μ q
  have h_loc_23109 : ∀ k, a * ∑ i, aeval_tower_eq_eval_map (cf (Sum.inr i) k) * bG i - ∑ i, aeval_tower_eq_eval_map (cf (Sum.inl i) k) * bind_map_algebra_map i = 0 := by
    have := eq_zero_of_independent_scalar_sum o μ (Fin r) w (fun k => a * ∑ i, aeval_tower_eq_eval_map (cf (Sum.inr i) k) * bG i - ∑ i, aeval_tower_eq_eval_map (cf (Sum.inl i) k) * bind_map_algebra_map i)
      h_arg_1286 ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (normalized_weight_parameter_eq q).2, mul_sub, Finset.sum_sub_distrib] at differential_lie_comparison_id ⊢
      have s1 := weighted_minor_sum_comm (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => field_model_hom o μ (bG i)) (field_model_hom o μ a)
      have s2 := weighted_minor_sum_comm (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => field_model_hom o μ (bind_map_algebra_map i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at differential_lie_comparison_id
      exact differential_lie_comparison_id
  have h_exists_130 : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * coordinate_function o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [h_le_7478 _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * coordinate_function o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [coordinate_function]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := h_exists_130
  have bounded_polynomial_projection : ∀ q : Alg_100, T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R q) := fun q s x => by simp
  have hg' : T.ideal_tuple_condition j (∑ i, algebraMap Alg_100 T.R (cf (Sum.inr i) k) * G i) :=
    ideal_tuple_condition_sum_1 _ fun i => zero_add j ▸ ideal_tuple_condition_mul_4 (bounded_polynomial_projection _) (hG i).1
  have hf' : T.ideal_tuple_condition j (∑ i, algebraMap Alg_100 T.R (cf (Sum.inl i) k) * F i) :=
    ideal_tuple_condition_sum_1 _ fun i => zero_add j ▸ ideal_tuple_condition_mul_4 (bounded_polynomial_projection _) (hF i).1
  have h_loc_18849 : ∀ {ι' : Type} [Fintype ι'] (q : ι' → Alg_100) (H : ι' → T.R) (y' : complex_coordinate_condition D.n ℝ),
      coordinate_function o (∑ i, algebraMap Alg_100 T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * coordinate_function o (H i) y' := by
    intro ι' _ q H y'; simp [coordinate_function, map_sum, map_mul]
  have HE : ∀ q, T.φ (aeval_tower_eq_eval_map q) = T.ι (algebraMap Alg_100 T.R q) := fun q => by rw [(normalized_weight_parameter_eq q).1.2.2.2, map_one, div_one]
  have weierstrass_invariants_and_torsion_mem : differential_pair_condition (∑ i, aeval_tower_eq_eval_map (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap Alg_100 T.R (cf (Sum.inr i) k) * G i) (m.z h_ne_zero_319 ^ j) :=
    ⟨hg', int_109, ScaledDerivationConditions, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [sum_mul_div_right]⟩
  have cusp_norm_bounds : differential_pair_condition (∑ i, aeval_tower_eq_eval_map (cf (Sum.inl i) k) * bind_map_algebra_map i) j (∑ i, algebraMap Alg_100 T.R (cf (Sum.inl i) k) * F i) (m.z h_ne_zero_319 ^ j) :=
    ⟨hf', int_109, ScaledDerivationConditions, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [sum_mul_div_right]⟩
  have h_loc_23482 := sub_eq_zero.1 (h_loc_23109 k)
  have exists_uniform_factorial_threshold : T.ev x (∑ i, algebraMap Alg_100 T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← h_loc_18849, hs hg', h0, mul_zero])
  have complex_linear_part_basis := congrArg T.φ h_loc_23482
  rw [map_mul, cusp_norm_bounds.2.2.2, weierstrass_invariants_and_torsion_mem.2.2.2] at complex_linear_part_basis
  have h_loc_15661 := embedding_ne_zero ScaledDerivationConditions
  have v1 := field_model_independence o μ _ weierstrass_invariants_and_torsion_mem _ hy coordinate_hermitian_representation
  have v2 := field_model_independence o μ _ cusp_norm_bounds _ hy coordinate_hermitian_representation
  rw [← h_loc_23482, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs int_109, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using hypersurface_coefficients)] at v3
  refine ⟨j, _, fun g' h_loc_24954 => ?_, _, fun g' h_loc_24954 => ?_, hf', hg', exists_uniform_factorial_threshold, ?_, v3⟩
  · rw [Subgroup.mem_bot] at h_loc_24954; subst h_loc_24954; simp
  · rw [Subgroup.mem_bot] at h_loc_24954; subst h_loc_24954; simp
  · rw [← mul_div_assoc, div_left_inj' h_loc_15661] at complex_linear_part_basis
    exact complex_linear_part_basis
end

theorem exists_evaluation_compatible_field_hom
    (co : ∀ {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (C : D.LevelIndexedCoordinateFamily) (m : T.PadicComplexRealization), Is o 1 C 3 m → ∀ (K : analytic_matrix_data.ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : ConvexCoordinateChart m n),
        ∃ c : WeightedAutomorphyFactor μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.GeneratedFunctionAlgebra x → c.EquivariantDomainMap (o.pr x))
    (cm : ∀ {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (C : D.LevelIndexedCoordinateFamily) (m : T.PadicComplexRealization), Is o 1 C 3 m → ∀ x, D.complex_matrix_function_condition (o.pr x) → NaturalScalarFamilyCondition x) :
    multivariate_polynomial_valuation_condition := by
  intro T D o C m hm K μ
  exact ⟨field_model_hom o μ, ⟨fun x a z => ⟨fun h => coordinate_relation_of_val o μ h, fun h => value_of_model_coordinate_relation o μ hm h⟩,
    fun ι _ z a li h0 => eq_zero_of_independent_scalar_sum o μ ι z a li h0, fun g π hπ => exists_intertwining_model_action o μ g π hπ,
    fun x a ha hinv => exists_element_in_model_span o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => coordinate_relation_of_val o μ h) n a,
    fun x h => cm o C m hm x h, exists_matrix_representative hm⟩⟩

theorem valuation_of_elimination (wz : fib_100.analytic_mv_polynomial_condition) (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) : multivariate_polynomial_valuation_condition :=
  exists_evaluation_compatible_field_hom (fun _ _ _ hm _ _ _ eigenvalue_valuation_eq_of_integral_left_mul n a => DominatesAckermann.co hm eigenvalue_valuation_eq_of_integral_left_mul prime_field_principle_holds_1 wz n a)
    (fun _ _ _ hm x h => FiniteIntegralSums_1.smooth_mollifier_commutator_deriv_bound weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria (by norm_num) (by norm_num) hm x h)

end finite_scale_index.valuation_matrix_subring
