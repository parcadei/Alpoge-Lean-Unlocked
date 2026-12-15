module
public import P.Bounded_M58991
import P.PowUnit_M38715
import P.ExistsCountableCompatibleExtension_M76425
import P.RelTriangle_M51352
import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102

variable (T : Closed_1)

def TrivialPolynomialReduction (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.Bounded_1 Λ φ

namespace Closed_1

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem origin_mem_unit_cone : T.o ∈ T.C Unit := by
  have h := T.matrix_card_le Unit (T.mem_valuation_subring_of_is_integral_2 Unit)
  rwa [Ari_102.Closed_1.pow_unit_1] at h

theorem exists_nonneg_bound_of_trivial_reduction (h : TrivialPolynomialReduction T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.Bounded_1 Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (Ari_102.Closed_1.span_power_bound_antitone_1 (le_max_left φ 0) origin_mem_unit_cone).trans h1
  · exact h2.trans (Ari_102.Closed_1.span_power_bound_antitone_1 (neg_le_neg (le_max_left φ 0)) origin_mem_unit_cone)

theorem scaled_power_le_lattice_power (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.Bounded_1 Λ ψ) (a : ℝ) :
    T.exists_uniform_valuation_bound_of_is_algebraic (a + ψ) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic a (Λ.pow ι) := by
  have h_mem_1701 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have h_mem_1912 : Λ.pow ι ∈ T.C ι := T.matrix_card_le ι (CommensurableSublatticeFamily.pow_mem_witt_evaluation_submodule hΛ)
  rw [Ari_102.Closed_1.matrix_pow_prod_add_single a ψ h_mem_1701]
  refine (Ari_102.Closed_1.transform_le_transform_iff a (T.iterate_mem_ratio_closure ψ _ h_mem_1701) h_mem_1912).mpr ?_
  rw [Ari_102.Closed_1.transform_pow ψ origin_mem_unit_cone]
  exact Ari_102.int_102.Sub.span_insert_one_pow_mono hb.1

theorem span_pow_comparison (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.Bounded_1 Λ ψ) (a : ℝ) :
    T.exists_uniform_valuation_bound_of_is_algebraic a (Λ.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (a - ψ) (T.o.pow ι) := by
  have h_mem_1701 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have h_mem_1912 : Λ.pow ι ∈ T.C ι := T.matrix_card_le ι (CommensurableSublatticeFamily.pow_mem_witt_evaluation_submodule hΛ)
  rw [sub_eq_add_neg, Ari_102.Closed_1.matrix_pow_prod_add_single a (-ψ) h_mem_1701]
  refine (Ari_102.Closed_1.transform_le_transform_iff a h_mem_1912 (T.iterate_mem_ratio_closure (-ψ) _ h_mem_1701)).mpr ?_
  rw [Ari_102.Closed_1.transform_pow (-ψ) origin_mem_unit_cone]
  exact Ari_102.int_102.Sub.span_insert_one_pow_mono hb.2

theorem pow_mem_of_trivial_reduction (h : TrivialPolynomialReduction T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  CommensurableSublatticeFamily.pow_mem_witt_evaluation_submodule h.1

theorem rel_pow_finite_both_ways (h : TrivialPolynomialReduction T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise ⟨A, hA⟩ ⟨_, pow_mem_of_trivial_reduction h ι⟩, CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise ⟨_, pow_mem_of_trivial_reduction h ι⟩ ⟨A, hA⟩⟩

theorem shift_val_eq_negative_scale (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-s) A := by
  rw [T.matrix_family_identity (-s) ⟨A, hA⟩, neg_neg]

theorem rel_shift_pow_eq_mul_card (h : TrivialPolynomialReduction T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, pow_mem_of_trivial_reduction h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, pow_mem_of_trivial_reduction h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := pow_mem_of_trivial_reduction h ι
  have h_loc_13446 : Λ.pow ι ∈ T.C ι := T.matrix_card_le ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [shift_val_eq_negative_scale s hP]
    have e : T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← Ari_102.Closed_1.matrix_pow_prod_add_single s (-s) h_loc_13446, add_neg_cancel, Ari_102.Closed_1.zero_stage_eq_self h_loc_13446]
    calc Λ.pow ι = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-s) (Λ.pow ι) := T.ackermann_iterate_bound s hs _ (T.iterate_mem_ratio_closure (-s) _ h_loc_13446)
  refine ⟨hle, ?_⟩
  have h1 := CommensurableSublatticeFamily.density_sub_eq_relative_difference (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := CommensurableSublatticeFamily.density_shift (N := T.toCommensurableSublatticeFamily) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.ree_100 hle
  have eva_108 := CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have h_loc_21736 : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.shift s ι ⟨_, hP⟩).1 - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at h_loc_21736
    linarith
  rw [← h4, ENNReal.ofReal_toReal eva_108]

theorem scale_sup_shifted_pow (h : TrivialPolynomialReduction T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic t S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ - t) (Λ.pow ι)) := by
  have h_loc_13446 : Λ.pow ι ∈ T.C ι := T.matrix_card_le ι (pow_mem_of_trivial_reduction h ι)
  rw [Ari_102.Closed_1.transform_sup t hS (T.iterate_mem_ratio_closure _ _ h_loc_13446), ← Ari_102.Closed_1.matrix_pow_prod_add_single t (φ - t) h_loc_13446,
    show t + (φ - t) = φ by ring]

theorem sup_scaled_pow_mem_lattice (h : TrivialPolynomialReduction T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound_of_trivial_reduction h
  have hW := T.matrix_mem (φ + ψ) S hS
  have h_loc_15447 : T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι) ∈ T.L ι := Ari_102.Closed_1.transform_mem_of_mem φ (pow_mem_of_trivial_reduction h ι)
  have heq : S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι) = (S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ + ψ) (T.o.pow ι)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (scaled_power_le_lattice_power h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW h_loc_15447

theorem rel_sup_antitone (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := RelativeSubmoduleMeasure.rel_finset_sup_le_integral _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem rel_sup_scaled_pow_bound (h : TrivialPolynomialReduction T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι)) (S' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound_of_trivial_reduction h
  have h_mem_1701 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  rw [T.relative_measure_eq_of_le S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (rel_sup_antitone S S' ?_)
    refine (span_pow_comparison h.1 hb _).trans (Ari_102.Closed_1.span_power_bound_antitone_1 ?_ h_mem_1701)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (rel_sup_antitone S S' ?_)
    exact (Ari_102.Closed_1.span_power_bound_antitone_1 (Nat.le_ceil _) h_mem_1701).trans (scaled_power_le_lattice_power h.1 hb _)

theorem exists_common_lift_of_compatible_sup (h : TrivialPolynomialReduction T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound_of_trivial_reduction h
  have h_mem_1701 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have h_loc_13446 : Λ.pow ι ∈ T.C ι := T.matrix_card_le ι (pow_mem_of_trivial_reduction h ι)
  set k := ⌈ψ⌉₊ with hk
  have h_loc_9213 : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.exists_uniform_valuation_bound_of_is_algebraic ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow ι) := fun m =>
    (span_pow_comparison h.1 hb _).trans (Ari_102.Closed_1.span_power_bound_antitone_1 (by push_cast; linarith) h_mem_1701)
  have low : ∀ n : ℕ, T.exists_uniform_valuation_bound_of_is_algebraic ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι) := fun n =>
    (Ari_102.Closed_1.span_power_bound_antitone_1 (by push_cast; linarith) h_mem_1701).trans (scaled_power_le_lattice_power h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (Ari_102.Closed_1.transform_mem_of_mem _ (T.mem_valuation_subring_of_is_integral_2 ι))
  have exists_square_parameter_configuration : ∀ m : ℕ, S (m + k) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.exists_uniform_valuation_bound_of_is_algebraic ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow ι) :=
      Ari_102.Closed_1.span_power_bound_antitone_1 (by push_cast; linarith) h_mem_1701
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.exists_uniform_valuation_bound_of_is_algebraic ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.exists_uniform_valuation_bound_of_is_algebraic ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, h_mem_1180⟩ := T.limit (fun m => S (m + k) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow ι)) hmem exists_square_parameter_configuration
  have h_loc_15685 : ∀ n j : ℕ, S n = S (n + j) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.exists_uniform_valuation_bound_of_is_algebraic ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι) :=
        Ari_102.Closed_1.span_power_bound_antitone_1 (by push_cast; linarith) h_loc_13446
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.exists_uniform_valuation_bound_of_is_algebraic ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι) := by
        rw [h_mem_1180 (n + k)]
    _ = S (n + k + k) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (h_loc_15685 n (k + k)).symm

theorem tendsto_relative_scale_error_zero (h : TrivialPolynomialReduction T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (Λ.pow ι)) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound_of_trivial_reduction h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (MatrixSubspaces_1.rel_antitone_right_1 _ A ?_) (MatrixSubspaces_1.rel_monotone_left _ ?_ A)
  · have e := scaled_power_le_lattice_power (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := span_pow_comparison (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end Closed_1

def _root_.Ari_102.Closed_1.prime_condition_change_point (T : Closed_1) (Λ : T.Sub Unit) (h : TrivialPolynomialReduction T Λ) : Closed_1 :=
  { T with
    o := Λ
    mem_valuation_subring_of_is_integral_2 := fun ι _ => Closed_1.pow_mem_of_trivial_reduction h ι
    fin := fun _ hA => Closed_1.rel_pow_finite_both_ways h hA
    shift_bounds := fun s ι _ hs => Closed_1.rel_shift_pow_eq_mul_card h s ι hs
    shift_sup_initial := fun t φ _ _ _ hS => Closed_1.scale_sup_shifted_pow h t φ hS
    matrix_mem := fun φ _ _ _ hS => Closed_1.sup_scaled_pow_mem_lattice h φ hS
    relative_measure_eq_of_le := fun _ hS _ hS' => Closed_1.rel_sup_scaled_pow_bound h hS hS'
    limit := fun S hL hS => Closed_1.exists_common_lift_of_compatible_sup h S hL hS
    tails := fun _ hA => Closed_1.tendsto_relative_scale_error_zero h hA }

namespace Closed_1

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem change_point_origin (h : TrivialPolynomialReduction T Λ) : (T.prime_condition_change_point Λ h).o = Λ := rfl

@[simp] theorem change_point_lattice (h : TrivialPolynomialReduction T Λ) : (T.prime_condition_change_point Λ h).L ι = T.L ι := rfl

@[simp] theorem change_point_cone (h : TrivialPolynomialReduction T Λ) : (T.prime_condition_change_point Λ h).C ι = T.C ι := rfl

@[simp] theorem change_point_span_bound (h : TrivialPolynomialReduction T Λ) (t : ℝ) (S : T.Sub ι) : (T.prime_condition_change_point Λ h).exists_uniform_valuation_bound_of_is_algebraic t S = T.exists_uniform_valuation_bound_of_is_algebraic t S := rfl

@[simp] theorem change_point_relation (h : TrivialPolynomialReduction T Λ) (S S' : T.Sub ι) : (T.prime_condition_change_point Λ h).rel S S' = T.rel S S' := rfl

theorem density_pow_eq_card_mul (U : T.Sub Unit) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (U.pow ι) = Fintype.card ι * T.toCommensurableSublatticeFamily.compact_chart_density_gluing U := by
  simp only [CommensurableSublatticeFamily.compact_chart_density_gluing, Ari_102.Closed_1.pow_unit_1]
  rw [RelativeSubmoduleMeasure.relative_measure_pow_1, RelativeSubmoduleMeasure.relative_measure_pow_1, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem chart_density_difference (h : TrivialPolynomialReduction T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.compact_chart_density_gluing A = T.toCommensurableSublatticeFamily.compact_chart_density_gluing A - Fintype.card ι * T.toCommensurableSublatticeFamily.compact_chart_density_gluing Λ := by
  have h1 := CommensurableSublatticeFamily.density_sub_eq_relative_difference (N := T.toCommensurableSublatticeFamily) ⟨A, hA⟩ ⟨_, pow_mem_of_trivial_reduction h ι⟩
  have h2 := density_pow_eq_card_mul (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have h_loc_21736 : T.toCommensurableSublatticeFamily.compact_chart_density_gluing A - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end Closed_1

end ExtendedRiemannHypothesis_1.Sub_100
