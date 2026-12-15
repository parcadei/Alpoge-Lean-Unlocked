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

private theorem EquivariantAnalyticProjection.apply_residue_projection {β : Type} {p D : ℕ} {f : ℝ → β} (hf : EquivariantAnalyticProjection p D f) (a : ℝ) : f (dist_le_of_rare_residue_error p D a) = f a :=
  periodic_round_eq hf a

def Sig_100.local_approximation_bound (N : Sig_100 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, Cou_100 f → EquivariantAnalyticProjection p D f → MatrixNormScaling (N.fif_100 f) y y (c / (p : ℝ) ^ D)

namespace Sig_100.local_approximation_bound
variable {N N' : Sig_100 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem prime_condition_of_weighted_matrix (h : N.weighted_witt_matrix_condition y) : N.local_approximation_bound p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact MatrixNormScaling.matrix_norm_scaling_refl fun a => sta_104 (h a) f
theorem mono (h : N.local_approximation_bound p D c y) (hc : c ≤ c') : N.local_approximation_bound p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem exi_106 (h : N.local_approximation_bound p D c y) : N.exi_106.local_approximation_bound p D c y := fun f hf hp => by
  rw [fam_101]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.local_approximation_bound p D c y) (h' : N.local_approximation_bound p D c' y') : N.local_approximation_bound p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem mab_100 (h : N.local_approximation_bound p D c y) (h' : SquareCornerBounds y y' (c' / (p : ℝ) ^ D)) : N.local_approximation_bound p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).matrix_norm_scaling_left h'.symm).matrix_norm_scaling_right h').mono (le_of_eq (by ring))
theorem exists_adjoin_coeffs_of_valuation_cover (h : N.local_approximation_bound p D c y) {u : (Moc_101 M)ˣ} (hu : N.com_120 u.1) : N.local_approximation_bound p D c (unit_action_hom u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem local_approximation_map_iff {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) : (N.map h).local_approximation_bound p D c (induced_element_map h y) ↔ N.local_approximation_bound p D c y := by
  simp only [Sig_100.local_approximation_bound, ← fil_100, matrix_norm_scaling_induced_iff]
theorem presentation_support_restriction (hy : N'.weighted_witt_matrix_condition y) (h₁ : N'.weighted_witt_matrix_condition N.up) (h₂ : N'.weighted_witt_matrix_condition N.exi_145) (h : N.local_approximation_bound p D c (y ⊞₂ N'.up)) :
    N.local_approximation_bound p D c y :=
  fun f hf hp => (h f hf hp).presentation_support_restriction N'.adj_100 hy hy (exi_121.1 (compatible_weighted_locus h₁ h₂ f)).2
end Sig_100.local_approximation_bound

section Cell
variable {C : Fin_102 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : SquareIntegrableCellFunction C h₁) (H₂ : SquareIntegrableCellFunction C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem SquareIntegrableCellFunction.add : SquareIntegrableCellFunction C (h₁ + h₂) := ⟨H₁.mea_102.add H₂.mea_102, H₁.mem.add H₂.mem⟩
include H₁ in
theorem SquareIntegrableCellFunction.mul (a : ℝ) : SquareIntegrableCellFunction C fun x => a * h₁ x := ⟨H₁.mea_102.const_mul a, H₁.mem.const_mul a⟩
theorem transfer_scaling_of_sections (F₁ : (sig_101 H₁).local_approximation_bound p D c y) (F₂ : (sig_101 H₂).local_approximation_bound p D c' y) {φ : ℝ × ℝ → K} (hφ : Cou_100 φ)
    (p₁ : ∀ b, EquivariantAnalyticProjection p D fun a => φ (a, b)) (p₂ : ∀ a, EquivariantAnalyticProjection p D fun b => φ (a, b)) :
    MatrixNormScaling (lot_101 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (Cou_100 f ∧ EquivariantAnalyticProjection p D f) ∧ (Cou_100 g ∧ EquivariantAnalyticProjection p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : Cou_100 (1 : ℝ → K) ∧ EquivariantAnalyticProjection p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, Cou_100 f ∧ EquivariantAnalyticProjection p D f → Cou_100 g ∧ EquivariantAnalyticProjection p D g → Cou_100 (f * g) ∧ EquivariantAnalyticProjection p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      Cou_100 (T.indicator (1 : ℝ → K) ∘ dist_le_of_rare_residue_error p D) ∧ EquivariantAnalyticProjection p D (T.indicator (1 : ℝ → K) ∘ dist_le_of_rare_residue_error p D) :=
    fun T hT => ⟨(Cou_100.ind_100 hT).comp (measurable_residue_projection p D),
      fun a => congrArg (T.indicator 1) (periodic_residue_projection p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (dist_le_of_rare_residue_error p D (h₁ x), dist_le_of_rare_residue_error p D (h₂ x)) :=
    funext fun x => (((p₁ _).apply_residue_projection _).trans ((p₂ _).apply_residue_projection _)).symm
  rw [e]
  refine measurable_comp_generated (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.mea_102).map₂ (hg.1.comp H₂.mea_102) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [countable_transform_mul (hf.1.comp H₁.mea_102) (hg.1.comp H₂.mea_102), ← loc_108 H₁ hf.1, ← loc_108 H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (zero_set_family S)) (measurable_of_indicator_mem fun T hT => ?_)
      (measurable_of_indicator_mem fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem local_approximation_add (F₁ : (sig_101 H₁).local_approximation_bound p D c y) (F₂ : (sig_101 H₂).local_approximation_bound p D c' y) : (sig_101 (H₁.add H₂)).local_approximation_bound p D (c + c') y := by
  intro f hf hp
  rw [loc_108 _ hf]
  have hφ : Cou_100 fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, EquivariantAnalyticProjection p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, EquivariantAnalyticProjection p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := transfer_scaling_of_sections H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem torus_product_dist_bound (hp : p ≠ 0) (F₁ : (sig_101 H₁).local_approximation_bound p D c y) (F₂ : (sig_101 H₂).local_approximation_bound p D c' y) (t : Kˣ) :
    SquareCornerBounds (unit_action_hom ((sig_101 (H₁.add H₂)).tor p D t) • y) (unit_action_hom ((sig_101 H₁).tor p D t * (sig_101 H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (dis_103 p D (q.1 + q.2) - dis_103 p D q.1 - dis_103 p D q.2)
  have hψ : Cou_100 ψ := (Cou_100.van_100 ((((measurable_discretized_weight p D).comp measurable_add).sub
    ((measurable_discretized_weight p D).comp measurable_fst)).sub ((measurable_discretized_weight p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, EquivariantAnalyticProjection p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, discretized_weight_add_step hq, discretized_weight_add_step hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, EquivariantAnalyticProjection p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, discretized_weight_add_step hq, discretized_weight_add_step hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => transfer_scaling_of_sections H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : Cou_100 fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.mea_102.prodMk H₂.mea_102)
  have tor : Cou_100 fun a => (t : K) ^ dis_103 p D a := (discretized_weight_measurable p D).map ((t : K) ^ ·)
  set T := (sig_101 H₁).tor p D t * (sig_101 H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (sig_101 (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = lot_101 C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [Sig_100.tor_fst]
    rw [loc_108 _ tor, loc_108 _ tor, loc_108 _ tor, ← countable_transform_mul (tor.comp H₁.mea_102) (tor.comp H₂.mea_102),
      ← countable_transform_mul (by exact (tor.comp H₁.mea_102).map₂ (tor.comp H₂.mea_102) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine SquareCornerBounds.smul _ (square_bounds_iff_scaling.2 ?_)
  rw [inv_local_transfer hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem local_approximation_raise_level (hp : p ≠ 0) (e : ℕ) (F : (sig_101 (H₁.mul ((p : ℝ) ^ e))).local_approximation_bound p D c y) :
    (sig_101 H₁).local_approximation_bound p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : Cou_100 (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [loc_108 _ hg, e₁] at h
  rw [loc_108 _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem local_approximation_of_scale_bounds (p : ℕ) [Fact p.Prime] [CharP K p] {N : Sig_100 M} {y : M.F}
    (h : ∀ j i : ℕ, MatrixNormScaling (N.fif_100 fun a => integer_indexed_coefficients K (-1) (-1) i (dis_103 p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.local_approximation_bound p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), Cou_100 (g ∘ dis_103 p j) := fun j g => (discretized_weight_measurable p j).map g
  rw [show f = f ∘ dist_le_of_rare_residue_error p D from funext fun a => (hper.apply_residue_projection a).symm]
  refine measurable_comp_generated (S := prime_degree_function_set K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (level_functions_mul (by omega) D) ?_ ?_
    (measurable_residue_projection_generate hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = integer_indexed_coefficients K (-1) (-1) i ∘ dis_103 p (D + k)}
  refine (measurable_and_scaling_of_mem_span (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_coefficient_expansion p k hg
    have e : g ∘ dis_103 p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • integer_indexed_coefficients K (-1) (-1) i ∘ dis_103 p (D + k) :=
      funext fun a => by simp [co_mul_vec_eq_map_of_real_mul_vec]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def signed_level_condition (N : Sig_100 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.local_approximation_bound p D c (y D i)
namespace signed_level_condition
variable {N N' : Sig_100 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem prime_condition_of_weighted_matrix (h : ∀ D i, N.weighted_witt_matrix_condition (y D i)) : signed_level_condition N p y :=
  ⟨0, .of_forall fun D i => .prime_condition_of_weighted_matrix (h D i)⟩
theorem exi_106 (h : signed_level_condition N p y) : signed_level_condition N.exi_106 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).exi_106
theorem box (h : signed_level_condition N p y) (h' : signed_level_condition N p y') : signed_level_condition N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem congruent_up_to_unit_transfer (h : signed_level_condition N p y) (h' : con_103 p y y') : signed_level_condition N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).mab_100 (hD.2 i)⟩
theorem exists_adjoin_coeffs_of_valuation_cover (h : signed_level_condition N p y) {u : ℕ → ι → (Moc_101 M)ˣ} (hu : ∀ D i, N.com_120 (u D i).1) :
    signed_level_condition N p fun D i => unit_action_hom (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).exists_adjoin_coeffs_of_valuation_cover (hu D i)
theorem comp (h : signed_level_condition N p y) (f : ℕ → ι' → ι) : signed_level_condition N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem comparison_of_reindex_on_support {J : Type} [Finite J] (f : ι → J) (h : ∀ j, signed_level_condition N p fun D (i : {i // f i = j}) => y D i) :
    signed_level_condition N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end signed_level_condition

end Ari_102.Pri_101
