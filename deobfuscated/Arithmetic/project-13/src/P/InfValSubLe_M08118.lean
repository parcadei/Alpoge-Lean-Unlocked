import P.WittWeightMatrix_M64578

open Filter Topology
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1
open Ari_102 Ari_102.Pri_101

private theorem eval_mono {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : BoundedLatticePairs α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem sup_valuation_gap_le_sum {L : Type*} [Lattice L] [Con_101 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := Con_101.val_mono (inf_le_inf h h')
  linarith [Con_101.sym_101 a a', Con_101.sym_101 b b']

private theorem inf_val_sub_le {L : Type*} [Lattice L] [Con_101 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := Con_101.val_mono (sup_le_sup h h')
  linarith [Con_101.sym_101 a a', Con_101.sym_101 b b']

private theorem valuation_difference_bound {L : Type*} [Lattice L] [Con_101 L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (h_mem_1062 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (wed_100 : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have height_linear_forms_le := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (wed_100.sub_const (val v₀)))
  simp only [sub_self, add_zero] at height_linear_forms_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds height_linear_forms_le ?_ ?_
  · filter_upwards [h_mem_1062, hv₀] with ε h h' using Con_101.val_mono (mono h h')
  · filter_upwards [h_mem_1062, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendsto_step_valuation_from_left {L : Type*} [CompleteValuedLattice L] (y : Mri_100 L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have h_loc_17452 : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CompleteValuedLattice.is_glb_val_iinf (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (Con_101.val_mono (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := h_loc_17452.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (Con_101.val_mono (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem prime_residue_condition_117 : tendsto_step_eval_valuation := by
  intro α L _ x f b
  have low : ∀ z : BoundedLatticePairs α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact eval_mono (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendsto_step_valuation_from_left (f a) (b a)
  | sup x y hx hy => exact valuation_difference_bound (· ⊔ ·) sup_le_sup sup_valuation_gap_le_sum (low x) (low y) hx hy
  | inf x y hx hy => exact valuation_difference_bound (· ⊓ ·) inf_le_inf inf_val_sub_le (low x) (low y) hx hy

end w_arith.AllDegreesForm_1.CMFieldProperties_1
