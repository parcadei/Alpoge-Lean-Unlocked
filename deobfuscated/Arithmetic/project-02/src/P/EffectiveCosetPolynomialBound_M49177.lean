module
public import P.DerivationAevalIntPolynomial_M22715
public import P.AbsIntCastLe_M93038
public import P.FiniteSupportPosLog_M44843
public import P.Jump_M35996
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma indexed_polynomial_evaluation {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have exists_bounded_lattice_generators_1 : (marked_index_space.exists_geometric_bound_of_generators o : marked_index_space r B) ∉ coordinate_fiber o := by
    simp [coordinate_fiber, marked_index_space.exists_geometric_bound_of_generators]
  have h := intermediate_field_matrix_condition_8.etale.1 _ fun h => exists_bounded_lattice_generators_1 (intermediate_field_matrix_condition_8.subset_indices h)
  rw [intermediate_field_matrix_condition_8.keep _ exists_bounded_lattice_generators_1] at h
  simp [auxiliary_substitution_1, marked_index_space.exists_geometric_bound_of_generators, marked_coordinates, chart_quotient_relations, h0] at h

private lemma coordinate_ne_zero_of_eval_ne_zero {k : Type} [Field k] [NumberField k] {Z : PointedFieldExtension k r}
    {w : marked_index_space r B → Z.K} {F : Type} [Field F] {φ : w_arith.V.FieldValuedPoint Z.K F}
    {I : Fin Z.n → marked_index_space r B} (h : evaluate_indexed_coordinates Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold evaluate_indexed_coordinates
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma polynomial_growth_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have h_le_5319 : K ≤ G^[12] m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.thousand_le_majorant m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem effective_coset_polynomial_bound {G : ℕ → ℕ} (hG : Num_100 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousMatrixFamily ρ) (hlo_122 : effective_coset_condition_1 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : Bounded_1 g qs) {e : ℕ} (hs : (specialise_1 θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀)
    (h_loc_9818 : uniform_arithmetic_bounds_1 G (faltings_coset_bound G)) (φ : w_arith.V.FieldValuedPoint intermediate_field_matrix_condition_8.Z.K F)
    (hφ : ∀ i, intermediate_field_matrix_condition_8.w i ∈ φ.A ∧ φ.val (intermediate_field_matrix_condition_8.w i) = marked_coordinates θ qs e z o i)
    (hD : ∀ j i, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v (bv v))
    (h_arg_10118 : AbsoluteValue F ℝ → Fin intermediate_field_matrix_condition_8.Z.n → marked_index_space r B)
    (hI : ∀ v, evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (h_arg_10118 v) ≠ 0 ∧
      point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] intermediate_field_matrix_condition_8.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] intermediate_field_matrix_condition_8.m) * v (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (h_arg_10118 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (h_arg_10118 v t = marked_index_space.exists_factor_cyclic_quotient l b' ∨ h_arg_10118 v t = marked_index_space.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ h_arg_10118 v t = marked_index_space.exists_etale_principal_quotient b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (intermediate_field_matrix_condition_8.w (h_arg_10118 v t))) = 1 ∨
        ∃ b' : B, h_arg_10118 v t = marked_index_space.exists_etale_principal_quotient b' ∧ v (φ.val (intermediate_field_matrix_condition_8.w (h_arg_10118 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ w.1 (bv w.1)) ≤
      tuple_height_weight z (aeval z (specialise_1 θ qs)) e +
        ((Fintype.card (marked_index_space r B) * (e + 2) : ℕ) : ℝ) / (absolute_value_growth_bound G intermediate_field_matrix_condition_8.m + 1) * logHeight z +
        absolute_value_degree_bound G intermediate_field_matrix_condition_8.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] intermediate_field_matrix_condition_8.m
  set t := algebraMap k F θ
  set g' := absolute_value_growth_bound G intermediate_field_matrix_condition_8.m
  have ho : z o ≠ 0 := indexed_polynomial_evaluation intermediate_field_matrix_condition_8
  obtain ⟨μ', h_ne_zero_298, h_loc_6980, h_arg_12497⟩ := hlo_122.specialization_of_nonzero_coeff
  have hH : logHeight₁ t ≤ d * g := log_height_algebra_map_le h_ne_zero_298 h_loc_6980 h_arg_12497 F
  have hgm : g ≤ intermediate_field_matrix_condition_8.m := ((hG.weight_lt_of_boundary_bound g).le.trans hm₀).trans intermediate_field_matrix_condition_8.index_and_power_bounds
  have h_loc_22619 : intermediate_field_matrix_condition_8.m ≤ K := hG.le_iterate_of_growth 2 intermediate_field_matrix_condition_8.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.thousand_le_majorant intermediate_field_matrix_condition_8.m; exact_mod_cast (by omega : 1 ≤ K)
  have h_le_7226 : intermediate_field_matrix_condition_8.m ≤ g' := hG.le_iterate_of_growth 10 intermediate_field_matrix_condition_8.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', h_loc_7625, h_loc_2086⟩ :=
    effective_coset_polynomial_bound_2 hG ω hlo_122 hm₀ intermediate_field_matrix_condition_8
  rcases h_loc_9818 g' σ ν ρ' (hcard.trans h_le_7226) (fun i => Bounded_1.mono h_le_7226 (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (Exceptional_1.mono ?_ hex) h_loc_7625
    change G (G^[10] intermediate_field_matrix_condition_8.m) ≤ G^[16] intermediate_field_matrix_condition_8.m
    rw [← Function.iterate_succ_apply' G 10 intermediate_field_matrix_condition_8.m]
    exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (h_arg_10118 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v (bv v)
  have blo_104 : ∀ v, coordinate_minor x' v' (fun s => eqv (h_arg_10118 v (τ.symm s))) = J v :=
    fun v => (h_loc_2086 φ hφ hD (h_arg_10118 v)).symm
  have hf := hfr (fun v s => eqv (h_arg_10118 v.1 (τ.symm s))) (fun w s => eqv (h_arg_10118 w.1 (τ.symm s)))
    (fun v => by rw [blo_104]; exact (hI v.1).1) (fun w => by rw [blo_104]; exact (hI w.1).1)
  unfold w_arith.V.adelic_height faltings_coset_bound at hf
  simp only [blo_104] at hf
  set h_finite_125 : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (h_arg_10118 w.1 (τ.symm i)))) ≠ 1
  set h_finite_84 : FinitePlace F → ℝ :=
    fun w => if h_finite_125 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have h_loc_18321 : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have h_loc_16021 : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) h_loc_16021.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have h_loc_8976 : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have h_loc_16021 : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) h_loc_16021.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have h_loc_21912 : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine finite_support_diagonal (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine finite_support_log_place_sup _ _ ?_
    by_contra szp_100
    simp only [not_exists, not_and, not_not] at szp_100
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [szp_100 f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have h_loc_16254 : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    finite_support_diagonal (fun w : FinitePlace F => h_arg_10118 w.1)
      (fun I w => Real.log (w (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ I)))
      fun w₀ => x_loc_15.finite_support_log_finite_place_selection _
  have h_finite_130 : (Function.support h_finite_84).Finite := by
    refine finite_support_diagonal (fun w : FinitePlace F => h_arg_10118 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have eva_108 : ∀ i : σ, x' (eqv (h_arg_10118 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact coordinate_ne_zero_of_eval_ne_zero (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (eva_108 i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have h_loc_1127 := x_loc_15.finite_support_pos_log (F := F) t
  have h_loc_14808 :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - h_finite_84 w).Finite :=
    (h_loc_16254.union h_finite_130).subset (Function.support_sub _ _)
  have h_loc_23586 : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    h_loc_1127.subset fun w hw => right_ne_zero_of_mul hw
  have h_loc_12545 : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_finite_84 w) +
        ∑ᶠ w : FinitePlace F, h_finite_84 w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have h_loc_15446 := (h_loc_14808.union h_finite_130).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib h_loc_14808 h_finite_130, ← finsum_add_distrib h_loc_15446 h_loc_23586]
    refine finsum_le_finsum h_loc_21912 ((h_loc_15446.union h_loc_23586).subset (Function.support_add _ _))
      fun w => ?_
    have := h_loc_8976 w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - h_finite_84 w + h_finite_84 w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, h_finite_125 w → w t ≤ 1 →
      ∃ b, w (aeval z (specialise_1 θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have com_102 : x' (eqv (h_arg_10118 w.1 (τ.symm i))) = φ.val (intermediate_field_matrix_condition_8.w (h_arg_10118 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [com_102] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (intermediate_field_matrix_condition_8.w (h_arg_10118 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', homogeneous_specialization_on_chart θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have h_mem_572 : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (specialise_1 θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one h_mem_572] at hlt
  have h_loc_6260 : ∑ᶠ w : FinitePlace F, h_finite_84 w ≤ tuple_height_weight z (aeval z (specialise_1 θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert log_norm_sum_le_tuple_height_with_error z log_height_le_of_size_bound e t h_finite_125 hT
  have h_loc_19043 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have eval2_smul_of_is_homogeneous : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (h_loc_18321 v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, eval2_smul_of_is_homogeneous,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (marked_index_space r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : marked_index_space r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact homogeneous_specialization_bound_2 hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_finite_84 w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [h_finite_84, h_finite_125]
    split_ifs <;> rfl
  have h_loc_19150 : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have h_le_1134 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_loc_12950 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := log_abs_number_field_discr_nonneg_1 F
  have h_loc_23058 : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (marked_index_space r B) : ℝ) ≤ K := by
    have : Fintype.card (marked_index_space r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans h_loc_22619
  have h_loc_8429 : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans h_loc_22619
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have log_height_linear_family := logHeight_nonneg z
  have h_ne_zero_173 := zero_le_logHeight₁ t
  have h_measurable_43 : (G (g' + d) : ℝ) ≤ G (G^[12] intermediate_field_matrix_condition_8.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.iterate_le_size_add_mul (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] intermediate_field_matrix_condition_8.m + d) := by exact_mod_cast polynomial_growth_le_iterate_2 hG intermediate_field_matrix_condition_8.m d
  have h_loc_1919 : (0 : ℝ) ≤ G (G^[12] intermediate_field_matrix_condition_8.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (marked_index_space r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (marked_index_space r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (marked_index_space r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have h_loc_16179 : (Fintype.card (marked_index_space r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (marked_index_space r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have h_mem_588 : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (marked_index_space r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (marked_index_space r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have h_loc_22364 : (0 : ℝ) ≤ Fintype.card (marked_index_space r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have h_subset_84 : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have h_loc_1026 : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left h_loc_23058 has_matrix_derivative_at_ratio
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have h_loc_23519 : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] intermediate_field_matrix_condition_8.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have h_loc_2186 : (G (G^[12] intermediate_field_matrix_condition_8.m + d) : ℝ) ≤ G (G^[12] intermediate_field_matrix_condition_8.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h_loc_1919 (by linarith)
  have h_mem_2065 : (absolute_value_degree_bound G intermediate_field_matrix_condition_8.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] intermediate_field_matrix_condition_8.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] intermediate_field_matrix_condition_8.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold absolute_value_degree_bound; push_cast; ring
  have h_loc_6184 : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [h_loc_19150]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [h_loc_19043, h_loc_12545, h_loc_6260, hf', h_loc_19150, hsplit, hmul, h_loc_16179, h_mem_588, h_loc_23519, h_loc_2186, h_loc_1026, h_subset_84, hHK,
    hconst, h_mem_2065, h_loc_6184, hKP]

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
