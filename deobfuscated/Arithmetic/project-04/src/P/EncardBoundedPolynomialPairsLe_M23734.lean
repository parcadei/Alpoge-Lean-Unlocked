import P.HasPointCoordinates_M99558
import P.TendstoFstUltrafilter_M98904
import P.ExistsBoundedCounterexampleCondition_M60024

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.B
open Ari_102 Ari_102.number_field_zeta_condition w_arith.G
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale)

theorem abs_sum_map_sub_le {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem abs_map_sum_le_length_mul {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := abs_sum_map_sub_le l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem sum_map_div_const {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem abs_mul_le_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_mul_three_le {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  abs_mul_le_mul (abs_mul_le_mul hx hy) hz

theorem abs_sub_div_le_of_scaled_bound {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem weighted_sum_quotient_decomposition {α : Type} (l : List α) (c analytic_polynomial_condition_17 LT : α → ℝ) (A multivariate_polynomial_analytic_hypothesis ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * multivariate_polynomial_analytic_hypothesis ≤ (l.map fun f => c f * (analytic_polynomial_condition_17 f + LT f)).sum) :
    A * (multivariate_polynomial_analytic_hypothesis / ℓ) ≤ (l.map fun f => c f * (analytic_polynomial_condition_17 f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (analytic_polynomial_condition_17 f / ℓ + LT f / ℓ)) = l.map fun f => c f * (analytic_polynomial_condition_17 f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sum_map_div_const, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem le_sum_map_of_mem {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem finite_product_perturbation_bound {α : Type} (l : List α) (a a' g coordinate_field_variable complex_cross_ratio valuation_parameter_space height_parameter_space : α → ℝ) (γ intermediate_field_data_1 compatible_differential_systems k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |valuation_parameter_space f - coordinate_field_variable f| ≤ η) (hT : ∀ f ∈ l, |height_parameter_space f - complex_cross_ratio f| ≤ η)
    (hP1 : ∀ f ∈ l, |valuation_parameter_space f| ≤ 1) (pol_110 : ∀ f ∈ l, |height_parameter_space f| ≤ 1) (hK1 : |compatible_differential_systems| ≤ 1) (hK : |compatible_differential_systems - intermediate_field_data_1| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * intermediate_field_data_1 ≤ (l.map fun f => a f * g f * (coordinate_field_variable f + complex_cross_ratio f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * compatible_differential_systems ≤ (l.map fun f => a' f * g f * (valuation_parameter_space f + height_parameter_space f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    abs_sum_map_sub_le l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    abs_map_sum_le_length_mul l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have finite_prime_condition_of_max_valuation_diff := abs_sum_map_sub_le l (fun f => a' f * g f * (valuation_parameter_space f + height_parameter_space f)) (fun f => a f * g f * (coordinate_field_variable f + complex_cross_ratio f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have eval_product_coeff_relation : a' f * g f * (valuation_parameter_space f + height_parameter_space f) - a f * g f * (coordinate_field_variable f + complex_cross_ratio f) =
          (a' f - a f) * g f * (valuation_parameter_space f + height_parameter_space f) + a f * g f * ((valuation_parameter_space f - coordinate_field_variable f) + (height_parameter_space f - complex_cross_ratio f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have polynomial_differentiation : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |valuation_parameter_space f + height_parameter_space f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, pol_110 f hf])
      have hd : |(valuation_parameter_space f - coordinate_field_variable f) + (height_parameter_space f - complex_cross_ratio f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [eval_product_coeff_relation]
      exact (abs_add_le _ _).trans (add_le_add (abs_mul_three_le (ha' f hf) hg' hs) (abs_mul_three_le polynomial_differentiation hg' hd))
  have specialize_rename_inl_inl : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * compatible_differential_systems| ≤ l.length * (ε * k) * 1 :=
    abs_mul_le_mul e1 hK1
  have h_loc_1605 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have rename_middle_index := abs_mul_le_mul h_loc_1605 hK
  have h_loc_3520 : ((l.map fun f => a' f * g f).sum - γ) * compatible_differential_systems - ((l.map fun f => a f * g f).sum - γ) * intermediate_field_data_1 =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * compatible_differential_systems +
        ((l.map fun f => a f * g f).sum - γ) * (compatible_differential_systems - intermediate_field_data_1) := by ring
  rw [abs_le] at specialize_rename_inl_inl rename_middle_index finite_prime_condition_of_max_valuation_diff
  nlinarith [specialize_rename_inl_inl.1, specialize_rename_inl_inl.2, rename_middle_index.1, rename_middle_index.2, finite_prime_condition_of_max_valuation_diff.1, finite_prime_condition_of_max_valuation_diff.2]

def scale_of_tendsto_at_top (J : ℕ → ℝ) (blo_104 : Tendsto J atTop atTop) (n : ℕ) : UltrafilterScale :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, blo_104, n⟩

def prime_index_sequence {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → prime_measure_index_1 := fun v l i => y i v l

theorem exists_vanishing_bound_between {R : UltrafilterScale} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) ∧ b ≤ R.hom_100 z ∧ R.hom_100 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (UltrafilterScale.index_tendsto_at_top (R := R)).eventually_gt_atTop 0] with i hi blo_104
    exact ⟨(le_div_iff₀ blo_104).2 hi.1, (div_le_iff₀ blo_104).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) :=
    UltrafilterScale.tendsto_ultrafilter_of_bounded (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem homogeneous_vanishing_bound_eq_zero {R : UltrafilterScale} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (blo_104 : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.hom_100 z = 0 := by
  unfold UltrafilterScale.hom_100
  refine UltrafilterScale.padic_limit_eq_of_congruent ?_
  have dedekind_valuation : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [dedekind_valuation] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (blo_104 i))
  · filter_upwards [dedekind_valuation] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (blo_104 i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem abs_int_cast_le_exp (x : ℤ) : |(x : ℝ)| ≤ Real.exp (derivation_finset_prod x) := by
  rw [derivation_finset_prod, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem finite_family_of_uniform_bound {R : UltrafilterScale} (u : prime_measure_index_1) (C : ℝ) (h : ∀ i, derivation_finset_prod (u i) ≤ C * R.J i) : R.finite_family_count_condition u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (abs_int_cast_le_exp (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem log_to_nat_of_pos {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = derivation_finset_prod x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h_loc_21736 : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h_loc_21736
  rw [h1, derivation_finset_prod, abs_of_pos (by linarith), max_eq_right h2]

theorem abs_constraint_complexity_le_one {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : |bounded_complexity_of_uniform_implication p dep N y x x'| ≤ 1 := by
  unfold bounded_complexity_of_uniform_implication
  generalize x.eval (constraint_submodule_1 p dep N y) = A
  generalize x'.eval (constraint_submodule_1 p dep N y) = B
  have h1 : Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) B ≤ Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h_loc_21736 := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) B)
  rw [abs_le, Pri_101.subspace_distance_3]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem eventually_forall_mem_list {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem pairwise_forall_of_forall_pairwise {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def encard_bounded_polynomial_pairs_le (T : FiniteVariableData) : List (BoundedLatticePairs (SevenIndexConstraint T.ι T.V) × BoundedLatticePairs (SevenIndexConstraint T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem rule_kernel_pair_mem_bounded_pairs {T : FiniteVariableData} {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ encard_bounded_polynomial_pairs_le T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem rule_polynomial_pair_mem_bounded_pairs {T : FiniteVariableData} {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : Pad_200 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ encard_bounded_polynomial_pairs_le T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem rule_constraint_pair_mem_bounded_pairs {T : FiniteVariableData} {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : Pad_200 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, BoundedLatticePairs.atom (SevenIndexConstraint.t r.z {f.ϖ} r.θ)) ∈ encard_bounded_polynomial_pairs_le T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem affine_relation_parameter_bounds {T : FiniteVariableData} (hT : T.AdmissibleHeightParameters) {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (BoundedLatticePairs.box_principle_fold _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem exists_affine_small_boxes {T : FiniteVariableData} (hT : T.AdmissibleHeightParameters) :
    ∀ q ∈ encard_bounded_polynomial_pairs_le T, q.1.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem T.k) ∧ q.2.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((affine_relation_parameter_bounds hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section TorusCoordinateRealization
variable {T : FiniteVariableData} (hT : T.AdmissibleHeightParameters) {J : ℕ → ℝ} (blo_104 : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem derivation_prod_le_twice (i : ℕ) (v : T.V) (l : T.ι) : derivation_finset_prod (y i v l) ≤ 2 * J i := by
  have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have h_loc_16021 : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have val_151 : (0 : ℝ) < 1 / T.k := one_div_pos.2 matrix_comparison_of_local_data
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) h_loc_16021)

theorem symplectic_scale_bound (v : T.V) : BoundedAdjointLattice (scale_of_tendsto_at_top J blo_104 T.n) T.τ (prime_index_sequence y v) := by
  intro l
  have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have val_151 : (0 : ℝ) < 1 / T.k := one_div_pos.2 matrix_comparison_of_local_data
  refine ⟨finite_family_of_uniform_bound _ 2 fun i => derivation_prod_le_twice hT hV i v l, ?_⟩
  have := (exists_vanishing_bound_between (R := scale_of_tendsto_at_top J blo_104 T.n) (z := fun i => derivation_finset_prod (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem residue_vector_scale_bound (v : T.V) (wed_100 : v ∈ T.small) : G.ultrafilter_scale_condition (scale_of_tendsto_at_top J blo_104 T.n) (prime_index_sequence y v) := fun l =>
  ⟨finite_family_of_uniform_bound _ 2 fun i => derivation_prod_le_twice hT hV i v l,
    homogeneous_vanishing_bound_eq_zero (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v wed_100 l) fun i => (hV i).1⟩

theorem residue_vector_origin_eq_zero : prime_index_sequence y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem rule_weight_eq_or_residue_zero {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ prime_index_sequence y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem rule_weight_pos {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : Pad_200 T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.height_data_reindex r hr).1 f hf).1

theorem residue_index_depth {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : Pad_200 T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => derivation_finset_prod (y i r.z f.ϖ) / J i) ((scale_of_tendsto_at_top J blo_104 T.n).U : Filter ℕ)
        (𝓝 ((PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n))) ∧
      1 / (T.k : ℝ) ≤ (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n) ∧
      (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n) = (scale_of_tendsto_at_top J blo_104 T.n).hom_100 fun i => derivation_finset_prod (y i r.z f.ϖ) := by
    unfold PadicComplexValuation.depth
    congr 1
    funext i
    exact log_to_nat_of_pos (rule_weight_pos hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (scale_of_tendsto_at_top J blo_104 T.n).J i ≤ derivation_finset_prod (y i r.z f.ϖ) ∧
      derivation_finset_prod (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (scale_of_tendsto_at_top J blo_104 T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.height_data_reindex r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact exists_vanishing_bound_between (Eventually.of_forall hb) (one_div_pos.2 matrix_comparison_of_local_data).le

theorem residue_affine_relation {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : Pad_200 T.ι T.V} (hf : f ∈ r.pl) :
    (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).AffineRelationSystem (scale_of_tendsto_at_top J blo_104 T.n) := by
  have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (scale_of_tendsto_at_top J blo_104 T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := rule_weight_pos hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.height_data_reindex r hr).1 f hf
    by_contra hlt
    have h_loc_21736 : y i r.z f.ϖ = 1 := by omega
    rw [h_loc_21736] at h1
    have e1 : derivation_finset_prod 1 = 0 := by simp [derivation_finset_prod]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) matrix_comparison_of_local_data
    linarith
  · refine finite_family_of_uniform_bound _ 2 fun i => ?_
    show derivation_finset_prod (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (rule_weight_pos hT hV hr hf i).le]
    exact derivation_prod_le_twice hT hV i _ _

theorem residue_index_constraint {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).places_coprime (scale_of_tendsto_at_top J blo_104 T.n) (.fin (residue_index_sequence (prime_index_sequence y) r.z f'.ϖ))) := by
  have hlo_148 := pairwise_forall_of_forall_pairwise (fun i => ((hV i).2.height_data_reindex r hr).2)
  refine hlo_148.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((scale_of_tendsto_at_top J blo_104 T.n).U : Filter ℕ), Nat.Coprime (residue_index_sequence (prime_index_sequence y) r.z f.ϖ i) (residue_index_sequence (prime_index_sequence y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (rule_weight_pos hT hV hr hf i).le,
    Int.toNat_of_nonneg (rule_weight_pos hT hV hr hf' i).le]
  exact h i

end TorusCoordinateRealization

theorem bounded_lattice_pair_estimate {T : FiniteVariableData} (hT : T.AdmissibleHeightParameters) {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [CompleteValuedLattice 𝔏]
    (ev : BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → 𝔏) (D : BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : Pad_200 T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ encard_bounded_polynomial_pairs_le T, |Con_101.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (h_loc_17530 : ((r.pl.map fun f => a f * f.g).sum - r.γ) * Con_101.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (Con_101.rel (ev r.S) (ev f.P) + Con_101.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (h_arg_13908 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have val_151 : (0 : ℝ) < 1 / T.k := one_div_pos.2 matrix_comparison_of_local_data
  have hδ : 0 < δ := by rw [h_arg_13908]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast le_sum_map_of_mem T.rules (fun r => r.pl.length) r hr
  have h_loc_8746 := affine_relation_parameter_bounds hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ encard_bounded_polynomial_pairs_le T, |D q.1 q.2 - Con_101.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => abs_sub_div_le_of_scaled_bound hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := finite_product_perturbation_bound r.pl a a' (fun f => f.g) (fun f => Con_101.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => Con_101.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((h_loc_8746.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨val_151.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (rule_polynomial_pair_mem_bounded_pairs hr hf)) (fun f hf => ap _ (rule_constraint_pair_mem_bounded_pairs hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (rule_kernel_pair_mem_bounded_pairs hr)) h_loc_8746.1 hδ.le hδ.le
    (weighted_sum_quotient_decomposition r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ h_loc_17530)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [h_arg_13908]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) matrix_comparison_of_local_data.le) hδ.le

theorem determinant_system_residue_property (X : determinant_product_equations) : determinant_product_residue_condition_1 X := by
  intro hL hA hR T hT J y M hV
  have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have val_151 : (0 : ℝ) < 1 / T.k := one_div_pos.2 matrix_comparison_of_local_data
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have blo_104 : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (scale_of_tendsto_at_top J blo_104 T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_arg_13908]; positivity
  obtain ⟨s, hs⟩ := hA (scale_of_tendsto_at_top J blo_104 T.n) T.dep T.τ W T.k (prime_index_sequence y) (encard_bounded_polynomial_pairs_le T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (symplectic_scale_bound hT blo_104 hV') (exists_affine_small_boxes hT) hδ
  have h_loc_14562 := fun r (hr : r ∈ T.rules) => hR (scale_of_tendsto_at_top J blo_104 T.n) T.dep T.τ W s T.k (prime_index_sequence y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (symplectic_scale_bound hT blo_104 hV') (residue_vector_origin_eq_zero hT hV') (residue_vector_scale_bound hT blo_104 hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (rule_weight_eq_or_residue_zero hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, rule_weight_pos hT hV' hr hf,
      residue_affine_relation hT blo_104 hV' hr hf, lt_of_lt_of_le val_151 (residue_index_depth hT blo_104 hV' hr hf).2.1,
      by linarith [(residue_index_depth hT blo_104 hV' hr hf).2.2]⟩) (residue_index_constraint hT blo_104 hV' hr)
  have hU : ∀ᶠ i in ((scale_of_tendsto_at_top J blo_104 T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |derivation_finset_prod (y i r.z f.ϖ) / J i - (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n)| ≤ δ := by
    refine eventually_forall_mem_list T.rules (P := fun r i => ∀ f ∈ r.pl,
      |derivation_finset_prod (y i r.z f.ϖ) / J i - (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n)| ≤ δ) fun r hr => ?_
    refine eventually_forall_mem_list r.pl (P := fun f i =>
      |derivation_finset_prod (y i r.z f.ϖ) / J i - (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (residue_index_depth hT blo_104 hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have h_loc_6776 := (scale_of_tendsto_at_top J blo_104 T.n).tendsto_fst_ultrafilter.eventually hU
  have hnd := (scale_of_tendsto_at_top J blo_104 T.n).eventually_prime_not_dvd M (finite_family_of_uniform_bound M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have h_loc_15676 := (W.exi_138.const_mul_atTop s.period_index_pos).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, h_ne_51, eval2_smul_of_is_homogeneous, hbg⟩ := (hs.and (h_loc_6776.and (hnd.and ((W.small s.N).and h_loc_15676)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans eval2_smul_of_is_homogeneous)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, h_ne_51, ?_, by linarith, eval2_smul_of_is_homogeneous, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact bounded_lattice_pair_estimate hT hr (W.eval s (prime_index_sequence y)) (bounded_complexity_of_uniform_implication (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => abs_constraint_complexity_le_one _ _ _ _ _ _)
    (fun f => (PadicComplexValuation.fin (residue_index_sequence (prime_index_sequence y) r.z f.ϖ)).depth (scale_of_tendsto_at_top J blo_104 T.n)) (fun f => derivation_finset_prod (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (h_loc_14562 r hr) (fun f hf => hd r hr f hf) (fun f hf => (residue_index_depth hT blo_104 hV' hr hf).2) h_arg_13908 hm

end w_arith.B
