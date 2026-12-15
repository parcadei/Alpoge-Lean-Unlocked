module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

private lemma exists_interpolation_basis {K : Type} [Field K] {n : ℕ} (N : Submodule K (Fin n → K)) :
    ∃ S : Finset (Fin n), (∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i) ∧
      ∀ v ∈ N, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset (Fin n) => ∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i)
    Finset.card ⟨∅, by simpa using ⟨0, N.zero_mem⟩⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun v wed_100 h_mem_1658 => ?_⟩
  by_contra eva_108
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp eva_108
  have hiS : i ∉ S := fun h => hi (h_mem_1658 i h)
  have hP : ∀ t : Fin n → K, ∃ w ∈ N, ∀ j ∈ insert i S, w j = t j := by
    intro t
    obtain ⟨w, hw, h_loc_23872⟩ := hS.2 t
    refine ⟨w + ((t i - w i) / v i) • v, N.add_mem hw (N.smul_mem _ wed_100), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
      ring
    · simp [h_loc_23872 j hj, h_mem_1658 j hj]
  have hle := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
  rw [Finset.card_insert_of_notMem hiS] at hle
  omega

theorem exists_adapted_derivation_family {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (N : Submodule K (Fin n → K))
    (hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * D l (u p)) ∈ N) :
    ∃ (m : ℕ) (e : Fin m → Fin n → K) (σ : Fin m → Fin n), (∀ s, e s ∈ N) ∧
      (∀ s s', e s (σ s') = if s = s' then 1 else 0) ∧ (∀ v ∈ N, v = ∑ s, v (σ s) • e s) ∧
      ∀ v ∈ N, ∀ s p, ∑ l, v l * D l (e s p) = 0 := by
  classical
  obtain ⟨S, hsurj, hinj⟩ := exists_interpolation_basis N
  obtain ⟨σ, h_inj_80, h_arg_8189, h_loc_10511⟩ : ∃ σ : Fin S.card → Fin n, Function.Injective σ ∧
      (∀ s, σ s ∈ S) ∧ ∀ i ∈ S, ∃ s, σ s = i :=
    ⟨fun s => (S.equivFin.symm s : Fin n), fun a b h => S.equivFin.symm.injective (Subtype.ext h),
      fun s => (S.equivFin.symm s).2, fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩
  have h_mem_2398 : ∀ v ∈ N, (∀ s, v (σ s) = 0) → v = 0 := fun v wed_100 h => hinj v wed_100 fun i hi => by
    obtain ⟨s, rfl⟩ := h_loc_10511 i hi
    exact h s
  choose e he h_mem_184 using fun s : Fin S.card => hsurj fun i => if i = σ s then 1 else 0
  have hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    rw [h_mem_184 s (σ s') (h_arg_8189 s')]
    exact if_congr (h_inj_80.eq_iff.trans eq_comm) rfl rfl
  have hlo_136 : ∀ v ∈ N, v = ∑ s, v (σ s) • e s := by
    intro v wed_100
    have hmem : v - ∑ s, v (σ s) • e s ∈ N :=
      N.sub_mem wed_100 (N.sum_mem fun s _ => N.smul_mem _ (he s))
    refine sub_eq_zero.mp (h_mem_2398 _ hmem fun s' => ?_)
    simp [Finset.sum_apply, hδ]
  refine ⟨S.card, e, σ, he, hδ, hlo_136, fun v wed_100 s p => ?_⟩
  have h_loc_19121 : ∀ s', ∑ l, v l * D l (e s (σ s')) = 0 := by
    intro s'
    rw [hδ]
    split_ifs <;> simp
  have h0 : (fun p => ∑ l, v l * D l (e s p)) = 0 := by
    rw [hlo_136 _ (hN v wed_100 (e s) (he s))]
    exact Finset.sum_eq_zero fun s' _ => by simp only [h_loc_19121, zero_smul]
  exact congrFun h0 p

end Corollaries_1.GeneratedCotangent_1
