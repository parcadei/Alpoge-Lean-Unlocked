module

public import P.ExistsUniformTraceBound_M39365
public import P.UniformTestBounds_M33961
import P.DiscretizedWeightShift_M95957

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis PrimeCharacteristicSequences
variable {K : Type} [Field K] {M M' : Fin_101.{0} K} {X : Type} [MeasurableSpace X]

def EquivariantAnalyticProjection {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

def Sig_100.local_approximation_bound (N : Sig_100 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, Cou_100 f → EquivariantAnalyticProjection p D f → MatrixNormScaling (N.fif_100 f) y y (c / (p : ℝ) ^ D)

namespace Sig_100.local_approximation_bound
variable {N N' : Sig_100 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem prime_condition_of_weighted_matrix (h : N.weighted_witt_matrix_condition y) : N.local_approximation_bound p D 0 y := fun f _ _ =>
    by simpa using MatrixNormScaling.matrix_norm_scaling_refl fun a => Sig_100.sta_104 (n := N) (h a) f
theorem mono (h : N.local_approximation_bound p D c y) (hc : c ≤ c') : N.local_approximation_bound p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem exi_106 (h : N.local_approximation_bound p D c y) : N.exi_106.local_approximation_bound p D c y := fun f hf hp => by
  rw [Sig_100.fam_101]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.local_approximation_bound p D c y) (h' : N.local_approximation_bound p D c' y') : N.local_approximation_bound p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem mab_100 (h : N.local_approximation_bound p D c y) (h' : SquareCornerBounds y y' (c' / (p : ℝ) ^ D)) : N.local_approximation_bound p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).matrix_norm_scaling_right h').matrix_norm_scaling_left h'.symm using 1
  ring
theorem exists_adjoin_coeffs_of_valuation_cover (h : N.local_approximation_bound p D c y) {u : (Moc_101 M)ˣ} (hu : N.com_120 u.1) : N.local_approximation_bound p D c (unit_action_hom u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem local_approximation_map_iff {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) : (N.map h).local_approximation_bound p D c (induced_element_map h y) ↔
    N.local_approximation_bound p D c y := by simp only [Sig_100.local_approximation_bound, ← Sig_100.fil_100, matrix_norm_scaling_induced_iff]
theorem presentation_support_restriction (hy : N'.weighted_witt_matrix_condition y) (h₁ : N'.weighted_witt_matrix_condition N.up) (h₂ : N'.weighted_witt_matrix_condition N.exi_145) 
    (h : N.local_approximation_bound p D c (y ⊞₂ N'.up)) : N.local_approximation_bound p D c y := fun f hf hp =>
  (h f hf hp).presentation_support_restriction N'.adj_100 hy hy (Sig_100.exi_121.1 (Sig_100.compatible_weighted_locus (n := N') (m := N) h₁ h₂ f)).2
end Sig_100.local_approximation_bound

section Cell
variable {C : Fin_102 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : SquareIntegrableCellFunction C h₁) (H₂ : SquareIntegrableCellFunction C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem SquareIntegrableCellFunction.add : SquareIntegrableCellFunction C (h₁ + h₂) := ⟨H₁.mea_102.add H₂.mea_102, H₁.mem.add H₂.mem⟩
include H₁ in
theorem SquareIntegrableCellFunction.mul (a : ℝ) : SquareIntegrableCellFunction C fun x => a * h₁ x := ⟨H₁.mea_102.const_mul a, H₁.mem.const_mul a⟩
theorem transfer_scaling_of_sections (F₁ : (sig_101 H₁).local_approximation_bound p D c y) (F₂ : (sig_101 H₂).local_approximation_bound p D c' y) 
    {φ : ℝ × ℝ → K} (hφ : Cou_100 φ) (p₁ : ∀ b, EquivariantAnalyticProjection p D fun a => φ (a, b))
    (p₂ : ∀ a, EquivariantAnalyticProjection p D fun b => φ (a, b)) :
    MatrixNormScaling (lot_101 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : Cou_100 (1 : ℝ → K) ∧ EquivariantAnalyticProjection p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have derivation_residue_set : ∀ T : Set ℝ, MeasurableSet T → Cou_100 (T.indicator (1 : ℝ → K) ∘ dist_le_of_rare_residue_error p D) ∧ EquivariantAnalyticProjection p D
      (T.indicator (1 : ℝ → K) ∘ dist_le_of_rare_residue_error p D) :=
    fun T hT => ⟨(Cou_100.ind_100 hT).comp (measurable_residue_projection p D), (periodic_residue_projection p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (dist_le_of_rare_residue_error p D (h₁ x), dist_le_of_rare_residue_error p D (h₂ x)) from
    funext fun x => (periodic_round_eq (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (periodic_round_eq (f := fun a => φ (a, dist_le_of_rare_residue_error p D (h₂ x))) (p₁ _) _).symm]
  refine measurable_comp_generated
    (S := {F | ∃ f g : ℝ → K, Cou_100 f ∧ EquivariantAnalyticProjection p D f ∧ Cou_100 g ∧ EquivariantAnalyticProjection p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (measurable_of_indicator_mem fun T hT =>
        ⟨T.indicator 1 ∘ dist_le_of_rare_residue_error p D, 1, (derivation_residue_set T hT).1, (derivation_residue_set T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => dist_le_of_rare_residue_error p D (h₁ x)).trans (mul_one _).symm⟩)
      (measurable_of_indicator_mem fun T hT =>
        ⟨1, T.indicator 1 ∘ dist_le_of_rare_residue_error p D, one.1, one.2, (derivation_residue_set T hT).1, (derivation_residue_set T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => dist_le_of_rare_residue_error p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, function_subring_on, rfl⟩ _ ⟨f', g', hf', pf', hg', h_arg_12897, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (function_subring_on a) (h_arg_12897 a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.mea_102).map₂ (hg.comp H₂.mea_102) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, function_subring_on, rfl⟩
    rw [countable_transform_mul (hf.comp H₁.mea_102) (hg.comp H₂.mea_102), ← loc_108 H₁ hf, ← loc_108 H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg function_subring_on)
theorem local_approximation_add (F₁ : (sig_101 H₁).local_approximation_bound p D c y) (F₂ : (sig_101 H₂).local_approximation_bound p D c' y) :
    (sig_101 (H₁.add H₂)).local_approximation_bound p D (c + c') y := fun f hf hp => by
  rw [loc_108 _ hf]
  exact transfer_scaling_of_sections H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem torus_product_dist_bound (hp : p ≠ 0) (F₁ : (sig_101 H₁).local_approximation_bound p D c y) (F₂ : (sig_101 H₂).local_approximation_bound p D c' y)
    (t : Kˣ) :
    SquareCornerBounds (unit_action_hom ((sig_101 (H₁.add H₂)).tor p D t) • y)
      (unit_action_hom ((sig_101 H₁).tor p D t * (sig_101 H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => dis_103 p D (q.1 + q.2) - dis_103 p D q.1 - dis_103 p D q.2
  have matrix_transform_bound_mono_1 : Cou_100 e := (((discretized_weight_measurable p D).comp (measurable_fst.add measurable_snd)).map₂
    ((discretized_weight_measurable p D).comp measurable_fst) (· - ·)).map₂
    ((discretized_weight_measurable p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, MatrixNormScaling (lot_101 C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => transfer_scaling_of_sections H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (matrix_transform_bound_mono_1.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, discretized_weight_add_step hq, discretized_weight_add_step hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, discretized_weight_add_step hq, discretized_weight_add_step hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : Cou_100 f := (matrix_transform_bound_mono_1.comp (H₁.mea_102.prodMk H₂.mea_102)).map (t ^ ·)
  have s : Cou_100 fun a => (t : K) ^ dis_103 p D a := (discretized_weight_measurable p D).map _
  set T := (sig_101 H₁).tor p D t * (sig_101 H₂).tor p D t
  set T₀ := (sig_101 (H₁.add H₂)).tor p D t
  have s2 : Cou_100 ((fun a => (t : K) ^ dis_103 p D a) ∘ h₁ * (fun a => (t : K) ^ dis_103 p D a) ∘ h₂) :=
    (s.comp H₁.mea_102).map₂ (s.comp H₂.mea_102) (· * ·)
  have key : T₀.1 = T.1 * lot_101 C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, Sig_100.tor_fst, loc_108 _ s]
    rw [← countable_transform_mul (s.comp H₁.mea_102) (s.comp H₂.mea_102),
      ← countable_transform_mul s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (Moc_101 M)ˣ := T⁻¹ * T₀
  have hu : u.1 = lot_101 C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (square_bounds_iff_scaling.2 ⟨?_, ?_⟩).smul (unit_action_hom T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact inv_local_transfer hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem local_approximation_raise_level (hp : p ≠ 0) (e : ℕ) (F : (sig_101 (H₁.mul ((p : ℝ) ^ e))).local_approximation_bound p D c y) :
    (sig_101 H₁).local_approximation_bound p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : Cou_100 fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [loc_108 _ hs] at g
  rw [loc_108 _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem local_approximation_of_scale_bounds (p : ℕ) [Fact p.Prime] [CharP K p] {N : Sig_100 M} {y : M.F}
    (h : ∀ j i : ℕ, MatrixNormScaling (N.fif_100 fun a => integer_indexed_coefficients K (-1) (-1) i (dis_103 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.local_approximation_bound p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ dist_le_of_rare_residue_error p D from funext fun a => (periodic_round_eq hper a).symm]
  refine measurable_comp_generated (S := prime_degree_function_set K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (level_functions_mul hp.ne_zero D)
    ?_ ?_ (measurable_residue_projection_generate hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (discretized_weight_measurable _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_coefficient_expansion p k hg
  refine (measurable_and_scaling_of_mem_span
    (S := {F | ∃ i < p ^ k, F = fun a => integer_indexed_coefficients K (-1) (-1) i (dis_103 p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (discretized_weight_measurable _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ dis_103 p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => integer_indexed_coefficients K (-1) (-1) i (dis_103 p (D + k) a) from funext fun a => by simp [co_mul_vec_eq_map_of_real_mul_vec]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def signed_level_condition (N : Sig_100 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.local_approximation_bound p D c (y D i)
namespace signed_level_condition
variable {N N' : Sig_100 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem prime_condition_of_weighted_matrix (h : ∀ D i, N.weighted_witt_matrix_condition (y D i)) : signed_level_condition N p y := ⟨0, .of_forall fun D i =>
    Sig_100.local_approximation_bound.prime_condition_of_weighted_matrix (h D i)⟩
theorem exi_106 (h : signed_level_condition N p y) : signed_level_condition N.exi_106 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).exi_106
theorem box (h : signed_level_condition N p y) (h' : signed_level_condition N p y') : signed_level_condition N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem congruent_up_to_unit_transfer (h : signed_level_condition N p y) (h' : con_103 p y y') : signed_level_condition N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).mab_100 (hD.2 i)⟩
theorem exists_adjoin_coeffs_of_valuation_cover (h : signed_level_condition N p y) {u : ℕ → ι → (Moc_101 M)ˣ} (hu : ∀ D i, N.com_120 (u D i).1) :
    signed_level_condition N p fun D i => unit_action_hom (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).exists_adjoin_coeffs_of_valuation_cover (hu D i)
theorem comp (h : signed_level_condition N p y) (f : ℕ → ι' → ι) : signed_level_condition N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem comparison_of_reindex_on_support {J : Type} [Finite J] (f : ι → J) 
    (h : ∀ j, signed_level_condition N p fun D (i : {i // f i = j}) => y D i) : signed_level_condition N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end signed_level_condition

end Ari_102.Pri_101
