module

public import P.CardFixedPointsEqTwo_M21101
public import P.ProjectiveFixedIffEigenvector_M54047
public import P.CardOrbitMulCardStabilizer_M98092
public import P.GaloisPreservesPair_M13146

@[expose] public section

namespace Corollaries_1

open scoped LinearAlgebra.Projectivization

theorem traceless_normalizer_or_small_projective_index (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ p ∣ Nat.card G) :
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  classical
  have hcard : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G =
      Nat.card (G.map (projective_permutation_action p)) := by
    rw [← ker_projective_action_eq_center, Subgroup.relIndex_ker]
  have exists_det_difference_representation (g : GL (Fin 2) (ZMod p)) :
      projective_permutation_action p g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    rw [← ker_projective_action_eq_center, MonoidHom.mem_ker]
  have h_loc_11950 (g) (hg : g ∈ G) : ¬ p ∣ orderOf g := fun hd ↦
    hG (hd.trans (Subgroup.orderOf_dvd_natCard G hg))
  have h2 : ∀ h : G.map (projective_permutation_action p), h ≠ 1 →
      {x : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2) | h • x = x}.ncard = 2 := by
    rintro ⟨h, hmem⟩ eva_108
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    exact card_fixed_points_eq_two (fun hc ↦ eva_108 (Subtype.ext ((exists_det_difference_representation g).2 hc))) (h_loc_11950 g hg)
  rcases finite_action_fixed_point_dichotomy h2 with
    h1 | ⟨x, y, hxy, hfix, ⟨h, hmem⟩, eva_108, hx, hy⟩ | ⟨hmem, h5⟩
  · refine Or.inl ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two],
      fun g hg ↦ Or.inl ?_⟩
    have : Subsingleton (G.map (projective_permutation_action p)) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      ((exists_det_difference_representation g).mp (congrArg Subtype.val
        (Subsingleton.elim (⟨_, Subgroup.mem_map_of_mem _ hg⟩ : G.map (projective_permutation_action p)) 1)))
    rw [← hc]
    exact Matrix.scalar_commute c (fun _ ↦ Commute.all _ _) _
  · obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    refine Or.inl ⟨2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1, ?_,
      traceless_part_of_coprime_order (fun hc ↦ eva_108 (Subtype.ext ((exists_det_difference_representation g).2 hc)))
        (h_loc_11950 g hg),
      fun g' hg' ↦ galois_preserves_pair hxy hx hy
        (hfix ⟨_, Subgroup.mem_map_of_mem _ hg'⟩)⟩
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [nsmul_eq_mul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · refine Or.inr ⟨hcard ▸ hmem, fun g hg ↦ ?_⟩
    obtain ⟨e, he, ten_101⟩ := h5 ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    exact ⟨e, he, (exists_det_difference_representation _).mp (by rw [map_pow]; exact congrArg Subtype.val ten_101)⟩

end Corollaries_1
