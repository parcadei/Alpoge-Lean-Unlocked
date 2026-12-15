import Mathlib
import P.WeierstrassMapAdditive_M72305
import P.WeierstrassDedekindValuationCondition_M52144
import P.WeierstrassMarkedValueRelation_M70814
import P.InterpolationBoundOfHeight_M36872
import P.WeierstrassMarkedValueRelation_M34468

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

def scaled_period_pair_2 (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem exists_period_pair_adjoin_1 (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with h_loc_17124
  have h_mem_2308 : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, wed_100, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp wed_100
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set ideal_polynomial_condition := scaled_period_pair_2 L N hN
  have h_loc_3728 : L.lattice ≤ S := le_sup_left
  have h_le_6944 : S ≤ ideal_polynomial_condition.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [ideal_polynomial_condition, scaled_period_pair_2]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [ideal_polynomial_condition, scaled_period_pair_2]
      field_simp
      linear_combination h
  let map_polynomial_family_comp := Submodule.basisOfPidOfLE h_le_6944 ideal_polynomial_condition.latticeBasis
  have bracket_cartan_lowering : Module.finrank ℤ S = map_polynomial_family_comp.1 := by
    rw [Module.finrank_eq_card_basis map_polynomial_family_comp.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis map_polynomial_family_comp.2
  have h_loc_10168 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono h_le_6944
    rwa [PeriodPair.finrank_lattice] at this
  have h_le_5501 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono h_loc_3728
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : map_polynomial_family_comp.1 = 2 := by omega
  let blm_100 : Module.Basis (Fin 2) ℤ S := map_polynomial_family_comp.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((blm_100.repr s 0 : ℤ) : ℂ) * (blm_100 0 : ℂ) + ((blm_100.repr s 1 : ℤ) : ℂ) * (blm_100 1 : ℂ) := by
    intro s
    have e := blm_100.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have hlo_136 : ⊤ ≤ Submodule.span ℝ (Set.range ![(blm_100 0 : ℂ), (blm_100 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(blm_100 0 : ℂ), (blm_100 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (h_loc_3728 L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (h_loc_3728 L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(blm_100 0 : ℂ), (blm_100 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hlo_136 (by simp)
  refine ⟨⟨(blm_100 0 : ℂ), (blm_100 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← h_mem_2308]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (blm_100 0).2) (S.smul_mem n (blm_100 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨blm_100.repr ⟨z, hz⟩ 0, blm_100.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem exists_lattice_with_prescribed_period (l : ℂ) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (T : (MarkedLabel l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : PeriodPairCorrespondence l, Λ.N = N ∧ Λ.trace_mul_nilpotent_eq_zero 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, h_loc_19112, h_arg_6139⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion l hlo_200 level_ne_one
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L1 h_arg_6139
  obtain ⟨z0, h_loc_8439⟩ := hsurj T
  have h_loc_5748 : ∀ k : ℤ, point_of_period_pair L1 (exists_adjoin_generator_smul_sq l) (MarkedLabel l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.marked_curve_uniformization l L1 log_height_add_le_of_finrank_le) k z0
    rw [zsmul_eq_mul] at this
    rw [← h_loc_8439]
    exact this
  have h_loc_19413 : ∀ k : ℕ, point_of_period_pair L1 (exists_adjoin_generator_smul_sq l) (MarkedLabel l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := h_loc_5748 k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have h_loc_25007 : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← exists_det_difference_representation, h_loc_19413, ← hT, addOrderOf_nsmul_eq_zero]
  have h_loc_11950 : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk h_loc_22265
    rw [← exists_det_difference_representation, h_loc_19413] at h_loc_22265
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero h_loc_22265)
  obtain ⟨L', hL'⟩ := exists_period_pair_adjoin_1 L1 z0 N (by omega) h_loc_25007
  obtain ⟨L2, h_arg_13926, h_arg_5815⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_formula L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [h_arg_13926]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have h_loc_2541 : period_kernel_subgroup L1 L2 (exists_adjoin_generator_smul_sq l) (MarkedLabel l) = AddSubgroup.zmultiples T := by
    rw [residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.period_kernel_eq_lattice_map l L1 L2 log_height_add_le_of_finrank_le]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = point_of_period_pair L1 (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z
      rw [e1, log_height_add_le_of_finrank_le, (exists_det_difference_representation _).2 hk, zero_add, h_loc_5748]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, h_loc_5748 k⟩
  obtain ⟨_, _, h_arg_3332, h_arg_8039, h_arg_6915⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_complex_submonoid_condition
  have dif_105 : M.det.natAbs = N := by
    rw [← h_arg_8039 l L1 L2 M h_arg_6139 h0 h1, h_loc_2541, valuation_pow_degree_le_of_total_degree_le, Nat.card_zmultiples, hT]
  have hprim := h_arg_6915 L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk h_loc_22265 => dif_105 ▸ h_loc_11950 k hk h_loc_22265⟩
  refine ⟨⟨L1, L2, M, h_loc_19112, h_arg_5815, h0, h1, hprim, h_arg_6139⟩, dif_105, ?_⟩
  show eventually_cubic_difference_relation (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (exists_adjoin_generator_smul_sq l) = _
  rw [if_neg (by decide), h_arg_3332 l L1 L2 h_arg_6139 hle, h_loc_2541]

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3
