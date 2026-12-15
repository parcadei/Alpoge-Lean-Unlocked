import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
set_option autoImplicit false

namespace SiegelGeometry
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma to_real_sub (A B : upper_half_plane_relation g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma to_real_add (A B : upper_half_plane_relation g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma to_real_transpose (A : upper_half_plane_relation g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma symplectic_form_to_real : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma to_real_single_one (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma real_matrix_eq_zero_of_trace_pairing (M : upper_half_plane_relation g ℝ) (h : ∀ C : upper_half_plane_relation g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [to_real_single_one, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma rat_matrix_eq_zero_of_trace_pairing (M : upper_half_plane_relation g ℚ) (h : ∀ C : upper_half_plane_relation g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma trace_commutator_cyclic {R : Type} [CommRing R] (A B X : upper_half_plane_relation g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma symplectic_trace_identity {R : Type} [CommRing R] (A B : upper_half_plane_relation g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma mem_real_lie_iff_trace_zero (𝔩 : Lie g) (T : Set (upper_half_plane_relation g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : upper_half_plane_relation g ℝ) :
    Y ∈ derivation_residue_set 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have h_loc_4613 : (𝔩 : Set (upper_half_plane_relation g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ real_span_of_rational_matrices (𝔩 : Set (upper_half_plane_relation g ℚ)) ↔ _
  rw [h_loc_4613]
  exact (period_coordinate_list_holds g).2.1 T Y

private lemma exists_trace_annihilator (𝔩 : Lie g) :
    ∃ T : Set (upper_half_plane_relation g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((period_coordinate_list_holds g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma residue_set_sinf (𝒮 : Set (Lie g)) : derivation_residue_set (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, derivation_residue_set 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => exists_trace_annihilator 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, h_mem_1809, hB⟩ => h 𝔥 h_mem_1809 B hB, fun h 𝔥 h_mem_1809 B hB => h B ⟨𝔥, h_mem_1809, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, mem_real_lie_iff_trace_zero _ _ h, mem_real_lie_iff_trace_zero _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 h_mem_1809 B hB => h B ⟨𝔥, h_mem_1809, hB⟩, fun h B ⟨𝔥, h_mem_1809, hB⟩ => h 𝔥 h_mem_1809 B hB⟩

private def matrix_lie_algebra (g : ℕ) : Lie g where
  carrier := {A | PlaceSpecialization A}
  zero_mem' := by simp [PlaceSpecialization]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, PlaceSpecialization] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, PlaceSpecialization] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, PlaceSpecialization, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma mem_matrix_set_iff_place_specialization (A : upper_half_plane_relation g ℚ) : A ∈ matrix_lie_algebra g ↔ PlaceSpecialization A := Iff.rfl

private lemma trace_mul_symplectic_eq_zero (A : upper_half_plane_relation g ℚ) : A ∈ matrix_lie_algebra g ↔
    ∀ C ∈ Set.range fun B : upper_half_plane_relation g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [mem_matrix_set_iff_place_specialization, PlaceSpecialization, Set.forall_mem_range]
  simp only [symplectic_trace_identity]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], rat_matrix_eq_zero_of_trace_pairing _⟩

private lemma mem_residue_set_iff_specialization (Y : upper_half_plane_relation g ℝ) : Y ∈ derivation_residue_set (matrix_lie_algebra g) ↔ PlaceSpecialization Y := by
  rw [mem_real_lie_iff_trace_zero _ _ trace_mul_symplectic_eq_zero, Set.forall_mem_range, PlaceSpecialization]
  simp only [to_real_add, to_real_mul, to_real_transpose, symplectic_form_to_real, symplectic_trace_identity]
  exact ⟨real_matrix_eq_zero_of_trace_pairing _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma mem_normalizer_iff_commutator_mem (𝔩 : Lie g) (Y : upper_half_plane_relation g ℝ) :
    Y ∈ derivation_residue_set 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ derivation_residue_set 𝔩 := by
  obtain ⟨T, hT⟩ := exists_trace_annihilator 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [trace_commutator_cyclic]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← trace_commutator_cyclic]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [mem_real_lie_iff_trace_zero _ _ hN]
  simp only [mem_real_lie_iff_trace_zero _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← trace_commutator_cyclic, ← to_real_mul, ← to_real_mul, ← to_real_sub]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [to_real_sub, to_real_mul, to_real_mul, trace_commutator_cyclic]
    exact h A hA B hB

private lemma exists_rational_centralizer (T : Set (upper_half_plane_relation g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ derivation_residue_set 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
  let 𝔷 : Lie g :=
    { carrier := {A | ∀ B ∈ T, A * B = B * A}
      zero_mem' := by simp
      add_mem' := by
        intro A A' hA hA' B hB
        rw [Matrix.add_mul, Matrix.mul_add, hA B hB, hA' B hB]
      smul_mem' := by
        intro c A hA B hB
        rw [Matrix.smul_mul, Matrix.mul_smul, hA B hB]
      lie_mem' := by
        intro A A' hA hA' B hB
        simp only [Ring.lie_def]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA' B hB, ← Matrix.mul_assoc, hA B hB,
          Matrix.mul_assoc A' A B, hA B hB, ← Matrix.mul_assoc, hA' B hB, Matrix.mul_assoc,
          Matrix.mul_assoc] }
  have hmem : ∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A := fun A => Iff.rfl
  have trace_bound_of_entry_bounds : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : upper_half_plane_relation g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [trace_commutator_cyclic, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact rat_matrix_eq_zero_of_trace_pairing _ fun C => by
        rw [← trace_commutator_cyclic]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [mem_real_lie_iff_trace_zero _ _ trace_bound_of_entry_bounds]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact real_matrix_eq_zero_of_trace_pairing _ fun C => by
      rw [← trace_commutator_cyclic, ← to_real_mul, ← to_real_mul, ← to_real_sub]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [to_real_sub, to_real_mul, to_real_mul, trace_commutator_cyclic, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem exponential_coordinate_list_holds : exponential_coordinate_list := by
  intro g
  refine ⟨residue_set_sinf, ⟨matrix_lie_algebra g, mem_matrix_set_iff_place_specialization, mem_residue_set_iff_specialization⟩,
    mem_normalizer_iff_commutator_mem, exists_rational_centralizer, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥}, complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥 := fun 𝔥 h => h
  have hmt : complex_of_rooted_direction_system τ ∈ derivation_residue_set (subobject_of_weighted_submodule τ) := by
    show complex_of_rooted_direction_system τ ∈ derivation_residue_set (sInf {𝔥 : Lie g | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥})
    rw [residue_set_sinf]
    simpa only [Submodule.mem_iInf] using hcx
  have commuting_matrix_polynomial_relation : complex_of_rooted_direction_system τ ∈ derivation_residue_set (matrix_lie_algebra g) :=
    (mem_residue_set_iff_specialization _).2 ((coefficient_norm_estimate g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (mem_matrix_set_iff_place_specialization A).1
    ((sInf_le (show matrix_lie_algebra g ∈ {𝔥 : Lie g | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥} from commuting_matrix_polynomial_relation) : subobject_of_weighted_submodule τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end SiegelGeometry
