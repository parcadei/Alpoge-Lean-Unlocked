module

public import P.ExistsIterateCloseToConstant_M86898

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def localized_indicator_weight_sub_eq (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def integer_constraint_entry (F : E.WeightSequenceData) (k j : ℕ) : characteristic_locus → mem_of_coordinate_extension E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev weight_stage (F : E.WeightSequenceData) (k : ℕ) : Type :=
  ((i : Fin k) → mem_of_coordinate_extension E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → mem_of_coordinate_extension E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.WeightSequenceData) (k : ℕ) : characteristic_locus → weight_stage F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def Alg_100 (F : E.WeightSequenceData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (localized_indicator_weight_sub_eq k F.S.r (some γ))

instance spectral_index_ne_zero (F : E.WeightSequenceData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (Alg_100 F k γ) := by
  unfold Alg_100; infer_instance

def weight_sequence_coordinate (F : E.WeightSequenceData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : characteristic_locus → mem_of_coordinate_extension E.w.D (Alg_100 F k γ) :=
  integer_constraint_entry F k (localized_indicator_weight_sub_eq k F.S.r (some γ))

def optional_place_transition (F : E.WeightSequenceData) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (localized_indicator_weight_sub_eq k F.S.r p.1) p.2

def witt_root_weight (E : BlowupSequenceOpenCover L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem indicator_index_le_rank (F : E.WeightSequenceData) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    localized_indicator_weight_sub_eq k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [localized_indicator_weight_sub_eq]; omega
  · have := i.isLt; simp only [localized_indicator_weight_sub_eq]; omega
  · simp only [localized_indicator_weight_sub_eq]; omega

theorem constraint_entry_diag (F : E.WeightSequenceData) (k : ℕ) : integer_constraint_entry F k k = F.X.X k := by
  simp [integer_constraint_entry]

theorem constraint_entry_succ (F : E.WeightSequenceData) (k : ℕ) : integer_constraint_entry F (k + 1) k = F.X.X' k := by
  simp [integer_constraint_entry]

theorem constraint_entry_stable (F : E.WeightSequenceData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    integer_constraint_entry F (k + 1) (localized_indicator_weight_sub_eq k F.S.r (some γ)) = integer_constraint_entry F k (localized_indicator_weight_sub_eq k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [localized_indicator_weight_sub_eq, integer_constraint_entry, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [localized_indicator_weight_sub_eq, integer_constraint_entry, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [localized_indicator_weight_sub_eq, integer_constraint_entry, h1, h2, if_false]

theorem weight_sequence_coordinate_inr (F : E.WeightSequenceData) (k : ℕ) : weight_sequence_coordinate F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [weight_sequence_coordinate, localized_indicator_weight_sub_eq, integer_constraint_entry, h1, if_false] <;> rfl

theorem weight_sequence_coordinate_inl_left (F : E.WeightSequenceData) (k : ℕ) (i : Fin k) : weight_sequence_coordinate F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [weight_sequence_coordinate, localized_indicator_weight_sub_eq, integer_constraint_entry, h1, if_true] <;> rfl

theorem weight_sequence_coordinate_inl_inr (F : E.WeightSequenceData) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    weight_sequence_coordinate F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [weight_sequence_coordinate, localized_indicator_weight_sub_eq, integer_constraint_entry, h1, if_false] <;> rfl

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end
