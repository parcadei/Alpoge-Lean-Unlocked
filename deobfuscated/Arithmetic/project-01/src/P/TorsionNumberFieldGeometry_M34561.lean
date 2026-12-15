import P.DifferentialGeneratingSystem_M97374
import P.TorsionMapOne_M69646

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.ModularPoints
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj TorsionPoints_1 Matrix

variable {K : Ground_1} {A B : AbelianVariety_1 K} {g g' : ℕ}

theorem dual_generating_system_comparison (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : complex_polynomial_family_condition Φ.L Φ'.L X) :
    torsion_map_lifting X A B := by
  obtain ⟨N, lie_103, hNX, hN⟩ := hT
  refine ⟨N, lie_103, hNX, fun n hn φ hφ h_loc_19729 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have h_loc_20120 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.exists_intertwining_endomorphism m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := torsion_basis_change (Φ.t m) (Φ'.t m) (Φ.exists_intertwining_endomorphism m).2 (Φ'.exists_intertwining_endomorphism m).1 (Φ'.exists_intertwining_endomorphism m).2 hφ
  have hc : ∀ s, M * pow_100 m (Φ.L.ρ s) = pow_100 m (Φ'.L.ρ s) * M := by
    intro s
    refine torsion_matrix_unique (Φ'.t m) (Φ'.exists_intertwining_endomorphism m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact h_loc_19729 s _ (h_loc_20120 p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.exists_intertwining_endomorphism m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem dual_generating_system_bound (Φ : DifferentialGeneratingSystem A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : labelled_configuration_relation Φ.L X) :
    marked_label_condition X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, lie_103, hNX, hN⟩ := hI m
  refine ⟨N, lie_103, hNX, fun φ hφ h_loc_22746 => ?_⟩
  have h_loc_20120 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.exists_intertwining_endomorphism m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := torsion_basis_change (Φ.t m) (Φ.t m) (Φ.exists_intertwining_endomorphism m).2 (Φ.exists_intertwining_endomorphism m).1 (Φ.exists_intertwining_endomorphism m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * local_parameter (ZMod m) u = local_parameter (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine torsion_matrix_unique (Φ.t m) (Φ.exists_intertwining_endomorphism m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := h_loc_22746 f (Φ.t m (Multiplicative.ofAdd p)) (h_loc_20120 p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.exists_intertwining_endomorphism m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end TorsionPoints_1.P.ModularPoints

theorem TorsionPoints_1.P.torsion_number_field_geometry : TorsionPoints_1.number_field_geometry_property := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨TorsionPoints_1.P.ModularPoints.dual_generating_system_comparison Φ Φ' X, TorsionPoints_1.P.ModularPoints.dual_generating_system_bound Φ X⟩
