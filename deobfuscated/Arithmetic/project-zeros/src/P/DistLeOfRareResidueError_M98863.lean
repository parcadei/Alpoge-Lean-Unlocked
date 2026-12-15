module

public import P.ExistsUniformTraceBound_M39365

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Ari_102.Pri_101.PrimeCharacteristicSequences
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M : Fin_101.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def zero_set_family {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem mul_mem_span_of_mul_closed {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    {f g : X → K} (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) :
    f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_iff.2 mul) h

theorem is_set_ring_of_mul_closed {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (zero_set_family S) := by
  classical
  refine ⟨?_, fun E F hE hF => ?_, fun E F hE hF => ?_⟩
  · simp only [zero_set_family, Set.mem_setOf_eq, Set.indicator_empty]
    exact zero_mem _
  · have h : (E ∪ F).indicator (1 : X → K) =
        E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [zero_set_family, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem (add_mem hE hF) (mul_mem_span_of_mul_closed mul hE hF)
  · have h : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [zero_set_family, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem hE (mul_mem_span_of_mul_closed mul hE hF)

variable {C : Fin_102 X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem measurable_and_scaling_of_mem_span {S : Set (X → K)} (simp : ∀ f ∈ S, Cou_100 f)
    (sh : ∀ f ∈ S, MatrixNormScaling (lot_101 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : Cou_100 f ∧ MatrixNormScaling (lot_101 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h : lot_101 C (0 : X → K) = 0 := by
      simpa using local_transfer_smul (C := C) (0 : K) (Cou_100.const (X := X) (0 : K))
    exact ⟨.const 0, h ▸ MatrixNormScaling.exists_bounded_local_ideal_expansion⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.map₂ hg.1 (· + ·), (local_transfer_add hf.1 hg.1).symm ▸ hf.2.add hg.2⟩
  | smul a f _ hf => exact ⟨hf.1.map (a * ·), (local_transfer_smul a hf.1).symm ▸ hf.2.smul a⟩

theorem measurable_comp_generated {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, Cou_100 f) (sh : ∀ f ∈ S, MatrixNormScaling (lot_101 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (zero_set_family S)] r) {g : Y → K} (hg : Cou_100 g) :
    MatrixNormScaling (lot_101 C (g ∘ r)) x y c := by
  refine tra_104 (is_set_ring_of_mul_closed mul) ?_ (fun E hE => ?_)
    (fun E hE => (measurable_and_scaling_of_mem_span simp sh hE).2) (hg.lie_102.mono (Set.range_comp_subset_range r g))
    fun k => hr (hg.mea_102 k)
  · simp only [zero_set_family, Set.mem_setOf_eq, Set.indicator_univ]
    exact Submodule.subset_span one
  · convert (measurable_and_scaling_of_mem_span simp sh hE).1.mea_102 1 using 1
    ext a; by_cases ha : a ∈ E <;> simp [ha]

theorem measurable_of_indicator_mem {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) :
    Measurable[.generateFrom (zero_set_family S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem inv_local_transfer {f : X → Kˣ} (hf : Cou_100 f) {u : (Moc_101 M)ˣ} (hu : u.1 = lot_101 C fun a => f a) :
    u⁻¹.1 = lot_101 C fun a => ((f a)⁻¹ : Kˣ) :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [hu, ← countable_transform_mul (hf.map Units.val) (hf.map fun k : Kˣ => ((k⁻¹ : Kˣ) : K))]
    exact (congrArg (lot_101 C) (funext fun a => (f a).mul_inv)).trans local_transfer_one

theorem measurable_discretized_weight (p D : ℕ) : Measurable (dis_103 p D) := (measurable_id.mul_const _).floor

theorem discretized_weight_measurable (p D : ℕ) : Cou_100 (dis_103 p D) := .van_100 (measurable_discretized_weight p D)

theorem discretized_weight_add_step {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    dis_103 p D (a + 1 / (p : ℝ) ^ D) = dis_103 p D a + 1 := by
  unfold dis_103
  rw [add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def dist_le_of_rare_residue_error (p D : ℕ) (a : ℝ) : ℝ := a - dis_103 p D a * (1 / (p : ℝ) ^ D)

theorem measurable_residue_projection (p D : ℕ) : Measurable (dist_le_of_rare_residue_error p D) :=
  measurable_id.sub
    (((measurable_of_countable ((↑) : ℤ → ℝ)).comp (measurable_discretized_weight p D)).mul_const _)

theorem periodic_residue_projection (p D : ℕ) : Function.Periodic (dist_le_of_rare_residue_error p D) (1 / (p : ℝ) ^ D) := fun a => by
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · simp only [dist_le_of_rare_residue_error, discretized_weight_add_step hp]
    push_cast
    ring

theorem periodic_round_eq {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D))
    (a : ℝ) : f (dist_le_of_rare_residue_error p D a) = f a :=
  hf.sub_int_mul_eq _

end Ari_102.Pri_101.PrimeCharacteristicSequences
