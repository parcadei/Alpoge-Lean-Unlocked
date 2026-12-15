import Mathlib
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SchemeOverField_M99152

universe u

noncomputable section

namespace SchemeGeometry_7

structure SpecializationInduction where
  scheme_ideal_index_condition : ∀ T : SchemeOverField.{u},
    (∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) → ℕ → T.UltrafilterSpecialization
  scheme_condition_12 : ∀ T : SchemeOverField.{u},
    (∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization) → T.UltrafilterSpecialization
  scheme_with_ideal_condition : ∀ T : SchemeOverField.{u},
    (∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) → T.UltrafilterSpecialization

namespace SpecializationInduction

def iterate_scheme_data (B : SpecializationInduction.{u}) (L : scheme_parameter_type.{u}) (j : ℕ) :
    scheme_parameter_type.{u} :=
  fun T => B.scheme_ideal_index_condition T (fun S _ => L S) j

theorem iterate_scheme_data_eq (B : SpecializationInduction.{u}) (L : scheme_parameter_type.{u}) (j : ℕ)
    (T : SchemeOverField.{u}) :
    B.iterate_scheme_data L j T = B.scheme_ideal_index_condition T (fun S _ => L S) j := rfl

def specialization_parameter (B : SpecializationInduction.{u}) (D : ℕ → scheme_parameter_type.{u}) :
    scheme_parameter_type.{u} :=
  fun T => B.scheme_with_ideal_condition T (fun S _ j => D j S)

theorem ideal_condition_step_eq (B : SpecializationInduction.{u}) (D : ℕ → scheme_parameter_type.{u})
    (T : SchemeOverField.{u}) :
    B.specialization_parameter D T = B.scheme_with_ideal_condition T (fun S _ j => D j S) := rfl

def specialization_step (B : SpecializationInduction.{u}) (A : scheme_parameter_type.{u}) :
    scheme_parameter_type.{u} :=
  fun T => B.scheme_condition_12 T (fun S _ => A S)

theorem scheme_condition_step_eq (B : SpecializationInduction.{u}) (A : scheme_parameter_type.{u})
    (T : SchemeOverField.{u}) :
    B.specialization_step A T = B.scheme_condition_12 T (fun S _ => A S) := rfl

def con_101 (B : SpecializationInduction.{u}) (L : SchemeDataPair.{u}) : SchemeDataPair.{u} where
  scheme_condition_12 := B.specialization_step (B.specialization_parameter (fun j => B.iterate_scheme_data L.scheme_condition_12 j))
  scheme_with_ideal_condition := B.specialization_parameter (fun j => B.iterate_scheme_data L.scheme_condition_12 j)

@[simp] theorem succ_ideal_condition (B : SpecializationInduction.{u}) (L : SchemeDataPair.{u}) :
    (B.con_101 L).scheme_with_ideal_condition = B.specialization_parameter (fun j => B.iterate_scheme_data L.scheme_condition_12 j) := rfl

@[simp] theorem succ_scheme_condition (B : SpecializationInduction.{u}) (L : SchemeDataPair.{u}) :
    (B.con_101 L).scheme_condition_12 =
      B.specialization_step (B.specialization_parameter (fun j => B.iterate_scheme_data L.scheme_condition_12 j)) := rfl

def iterate_scheme_transform (B : SpecializationInduction.{u}) : ℕ → SchemeDataPair.{u}
  | 0 => scheme_data_pair.{u}
  | n + 1 => B.con_101 (B.iterate_scheme_transform n)

def scheme_data_at (B : SpecializationInduction.{u}) (n : ℕ) : SchemeDataPair.{u} := B.con_101 (B.iterate_scheme_transform n)

@[simp] theorem iterate_scheme_transform_zero (B : SpecializationInduction.{u}) :
    B.iterate_scheme_transform 0 = scheme_data_pair.{u} := rfl

theorem scheme_data_at_eq_succ (B : SpecializationInduction.{u}) (n : ℕ) :
    B.scheme_data_at n = B.con_101 (B.iterate_scheme_transform n) := rfl

@[simp] theorem iterate_transform_succ (B : SpecializationInduction.{u}) (n : ℕ) :
    B.iterate_scheme_transform (n + 1) = B.scheme_data_at n := rfl

def stage_parameter (B : SpecializationInduction.{u}) (n : ℕ) (j : ℕ) : scheme_parameter_type.{u} :=
  B.iterate_scheme_data (B.iterate_scheme_transform n).scheme_condition_12 j

theorem scheme_data_at_ideal_condition (B : SpecializationInduction.{u}) (n : ℕ) :
    (B.scheme_data_at n).scheme_with_ideal_condition = B.specialization_parameter (fun j => B.stage_parameter n j) := rfl

theorem scheme_data_at_scheme_condition (B : SpecializationInduction.{u}) (n : ℕ) :
    (B.scheme_data_at n).scheme_condition_12 = B.specialization_step (B.scheme_data_at n).scheme_with_ideal_condition := rfl

structure SchemeInductionHypotheses (B : SpecializationInduction.{u}) : Prop where
  height_bound_eq : ∀ (n : ℕ) (L O : scheme_parameter_type.{u}),
    MarkedReductionCertificate (fun d => d < n) L O →
    ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (B.iterate_scheme_data L j) L
  relative_height_bound_eq : ∀ (n : ℕ) (L O : scheme_parameter_type.{u}),
    MarkedReductionCertificate (fun d => d < n) L O →
    IdealSheafShiftPrinciple (fun d => d ≤ n) (fun j => B.iterate_scheme_data L j)
  spectral_map_eq : ∀ (n : ℕ) (A L : scheme_parameter_type.{u}),
    IdealSequenceCertificate (fun d => d ≤ n) A L →
    MarkedReductionCertificate (fun d => d ≤ n) (B.specialization_step A) A
  resolution_bound_eq : ∀ (n : ℕ) (D : ℕ → scheme_parameter_type.{u}) (L O : scheme_parameter_type.{u}),
    MarkedReductionCertificate (fun d => d < n) L O →
    (∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (D j) L) →
    IdealSheafShiftPrinciple (fun d => d ≤ n) D →
    IdealSequenceCertificate (fun d => d ≤ n) (B.specialization_parameter D) L

private theorem lift_scheme_ideal_condition (B : SpecializationInduction.{u}) (L L' : SchemeDataPair.{u})
    (T : SchemeOverField.{u})
    (h : ∀ S : SchemeOverField.{u}, S.dim < T.dim → L.scheme_condition_12 S = L'.scheme_condition_12 S) :
    (B.con_101 L).scheme_with_ideal_condition T = (B.con_101 L').scheme_with_ideal_condition T := by
  have h_loc_24996 : (fun (S : SchemeOverField.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.iterate_scheme_data L.scheme_condition_12 j S)
      = (fun (S : SchemeOverField.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.iterate_scheme_data L'.scheme_condition_12 j S) := by
    funext S hS j
    have hinner : (fun (S' : SchemeOverField.{u}) (_ : S'.dim < S.dim) => L.scheme_condition_12 S')
        = (fun (S' : SchemeOverField.{u}) (_ : S'.dim < S.dim) => L'.scheme_condition_12 S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.scheme_ideal_index_condition S (fun S' _ => L.scheme_condition_12 S') j
        = B.scheme_ideal_index_condition S (fun S' _ => L'.scheme_condition_12 S') j
    exact congrArg (fun f => B.scheme_ideal_index_condition S f j) hinner
  show B.scheme_with_ideal_condition T (fun S _ j => B.iterate_scheme_data L.scheme_condition_12 j S)
      = B.scheme_with_ideal_condition T (fun S _ j => B.iterate_scheme_data L'.scheme_condition_12 j S)
  exact congrArg (B.scheme_with_ideal_condition T) h_loc_24996

private theorem scheme_condition_independent_of_lift (B : SpecializationInduction.{u}) (L L' : SchemeDataPair.{u})
    (T : SchemeOverField.{u})
    (h : ∀ S : SchemeOverField.{u}, S.dim < T.dim → L.scheme_condition_12 S = L'.scheme_condition_12 S) :
    (B.con_101 L).scheme_condition_12 T = (B.con_101 L').scheme_condition_12 T := by
  have h_loc_24996 : (fun (S : SchemeOverField.{u}) (_ : S.dim ≤ T.dim) => (B.con_101 L).scheme_with_ideal_condition S)
      = (fun (S : SchemeOverField.{u}) (_ : S.dim ≤ T.dim) => (B.con_101 L').scheme_with_ideal_condition S) := by
    funext S hS
    exact lift_scheme_ideal_condition B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.scheme_condition_12 T (fun S _ => (B.con_101 L).scheme_with_ideal_condition S)
      = B.scheme_condition_12 T (fun S _ => (B.con_101 L').scheme_with_ideal_condition S)
  exact congrArg (B.scheme_condition_12 T) h_loc_24996

private theorem iterate_scheme_condition_eq (B : SpecializationInduction.{u}) :
    ∀ (d : ℕ) (T : SchemeOverField.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.iterate_scheme_transform m).scheme_condition_12 T = (B.iterate_scheme_transform M).scheme_condition_12 T ∧
        (B.iterate_scheme_transform m).scheme_with_ideal_condition T = (B.iterate_scheme_transform M).scheme_with_ideal_condition T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : SchemeOverField.{u}, S.dim < T.dim →
          (B.iterate_scheme_transform m').scheme_condition_12 S = (B.iterate_scheme_transform M').scheme_condition_12 S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨scheme_condition_independent_of_lift B (B.iterate_scheme_transform m') (B.iterate_scheme_transform M') T h0,
        lift_scheme_ideal_condition B (B.iterate_scheme_transform m') (B.iterate_scheme_transform M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : SchemeOverField.{u}, S.dim < T.dim →
          (B.iterate_scheme_transform m').scheme_condition_12 S = (B.iterate_scheme_transform M').scheme_condition_12 S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨scheme_condition_independent_of_lift B (B.iterate_scheme_transform m') (B.iterate_scheme_transform M') T h0,
        lift_scheme_ideal_condition B (B.iterate_scheme_transform m') (B.iterate_scheme_transform M') T h0⟩

private theorem iterate_scheme_transform_condition (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (n : ℕ) :
    MarkedReductionCertificate (fun d => d < n) (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition := by
  induction n with
  | zero => exact marked_reduction_of_forall_not _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have h_loc_11950 : IdealSequenceCertificate (fun d => d ≤ n) (B.scheme_data_at n).scheme_with_ideal_condition
          (B.iterate_scheme_transform n).scheme_condition_12 :=
        hB.resolution_bound_eq n (fun j => B.iterate_scheme_data (B.iterate_scheme_transform n).scheme_condition_12 j)
          (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition ih
          (fun j => hB.height_bound_eq n (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition ih j)
          (hB.relative_height_bound_eq n (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition ih)
      have hmax : MarkedReductionCertificate (fun d => d ≤ n) (B.scheme_data_at n).scheme_condition_12
          (B.scheme_data_at n).scheme_with_ideal_condition :=
        hB.spectral_map_eq n (B.scheme_data_at n).scheme_with_ideal_condition (B.iterate_scheme_transform n).scheme_condition_12 h_loc_11950
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem iterate_reduction_certificate (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses) (n : ℕ) :
    IdealSequenceCertificate (fun d => d ≤ n) (B.scheme_data_at n).scheme_with_ideal_condition (B.iterate_scheme_transform n).scheme_condition_12 :=
  hB.resolution_bound_eq n (fun j => B.iterate_scheme_data (B.iterate_scheme_transform n).scheme_condition_12 j)
    (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition
    (iterate_scheme_transform_condition B hB n)
    (fun j => hB.height_bound_eq n (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition
      (iterate_scheme_transform_condition B hB n) j)
    (hB.relative_height_bound_eq n (B.iterate_scheme_transform n).scheme_condition_12 (B.iterate_scheme_transform n).scheme_with_ideal_condition
      (iterate_scheme_transform_condition B hB n))

theorem specialization_condition_at (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses) (n : ℕ) :
    MarkedReductionCertificate (fun d => d ≤ n) (B.scheme_data_at n).scheme_condition_12 (B.scheme_data_at n).scheme_with_ideal_condition :=
  hB.spectral_map_eq n (B.scheme_data_at n).scheme_with_ideal_condition (B.iterate_scheme_transform n).scheme_condition_12
    (iterate_reduction_certificate B hB n)

theorem scheme_condition_stable_1 (B : SpecializationInduction.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : SchemeOverField.{u}) (hT : T.dim ≤ n) :
    (B.scheme_data_at N).scheme_condition_12 T = (B.scheme_data_at n).scheme_condition_12 T :=
  (iterate_scheme_condition_eq B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem scheme_condition_at_dim (B : SpecializationInduction.{u}) (T : SchemeOverField.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.scheme_data_at N).scheme_condition_12 T = (B.scheme_data_at T.dim).scheme_condition_12 T :=
  scheme_condition_stable_1 B hT T le_rfl

theorem scheme_condition_stable (B : SpecializationInduction.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : SchemeOverField.{u}) (hT : T.dim ≤ n) :
    (B.scheme_data_at N).scheme_with_ideal_condition T = (B.scheme_data_at n).scheme_with_ideal_condition T :=
  (iterate_scheme_condition_eq B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem ideal_condition_stable_at_dim (B : SpecializationInduction.{u}) (T : SchemeOverField.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.scheme_data_at N).scheme_with_ideal_condition T = (B.scheme_data_at T.dim).scheme_with_ideal_condition T :=
  scheme_condition_stable B hT T le_rfl

end SpecializationInduction

end SchemeGeometry_7
