module
public import P.WeierstrassRamificationCondition_M49703

@[expose] public section

namespace Corollaries_1.WeierstrassModel_2

open AbcStatement_1 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem galois_action_mul_3 (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    galois_action_on_points W (σ * τ) P = galois_action_on_points W σ (galois_action_on_points W τ P) := by
  change Affine.Point.map _ P = Affine.Point.map _ (Affine.Point.map _ P)
  rw [Affine.Point.map_map]
  rfl

omit [NumberField F] in
theorem galois_action_in_basis (W : WeierstrassCurve F) (p : ℕ)
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, galois_action_on_points W τ (e v) = e (g.1 *ᵥ v)) (v : Fin 2 → ZMod p) :
    galois_action_on_points W (τ ^ 3) (e v) = e ((g ^ 3).1 *ᵥ v) := by
  simp only [pow_succ, pow_zero, one_mul, galois_action_mul_3, hg, Units.val_mul, ← mulVec_mulVec]

theorem cube_upper_right_entry {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 0 1 = g 0 1 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem cube_lower_left_entry {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 1 0 = g 1 0 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem exists_eigenvector_of_diagonal_cube {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (g : Matrix (Fin 2) (Fin 2) K) (hei_103 : (g ^ 3) 0 1 = 0) (hlo_156 : (g ^ 3) 1 0 = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∃ c : K, g *ᵥ v = c • v := by
  rw [cube_upper_right_entry] at hei_103
  rw [cube_lower_left_entry] at hlo_156
  by_cases hq : g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0 = 0
  · set c := (g 0 0 + g 1 1) * (1 + ω)
    have dif_105 : (g - c • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      rw [det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, sub_zero, c]
      linear_combination (-1 : K) * hq + (g 0 0 + g 1 1) ^ 2 * hω
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := exists_mulVec_eq_zero_iff.mpr dif_105
    refine ⟨v, wed_100, c, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at height_cons_one_le_sum
    exact height_cons_one_le_sum
  · have hb : g 0 1 = 0 := by
      rcases mul_eq_zero.mp hei_103 with h | h
      · exact h
      · exact absurd h hq
    have hc : g 1 0 = 0 := by
      rcases mul_eq_zero.mp hlo_156 with h | h
      · exact h
      · exact absurd h hq
    refine ⟨![1, 0], by simp, g 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb, hc]

theorem exists_number_field_cube_root (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨(u : ZMod p), ?_⟩
  have h1 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have eva_108 : (u : ZMod p) ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have hmul : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) eva_108
  · exact h

omit [NumberField F] in
theorem torsion_action_matrix_criterion (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e)
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, galois_action_on_points W τ (e v) = e (g.1 *ᵥ v))
    (hx : ∀ R : weierstrass_representation_space W, p • R = 0 → (galois_action_on_points W (τ ^ 3) R).xRep = R.xRep) :
    (g.1 ^ 3) 0 1 = 0 ∧ (g.1 ^ 3) 1 0 = 0 := by
  have key : ∀ v, (g ^ 3).1 *ᵥ v = v ∨ (g ^ 3).1 *ᵥ v = -v := by
    intro v
    have h_loc_17970 : p • e v = 0 := by
      have wed_100 : p • v = 0 := by
        ext i
        simp
      rw [← map_nsmul, wed_100, map_zero]
    have hxv := hx (e v) h_loc_17970
    rw [galois_action_in_basis W p e τ g hg v, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hxv
    rcases hxv with h | h
    · exact Or.inl (he.1 h)
    · exact Or.inr (he.1 h)
  have h1 := key ![0, 1]
  have h2 := key ![1, 0]
  rw [Units.val_pow_eq_pow_val] at h1 h2
  constructor
  · rcases h1 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · rcases h2 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

def matrix_vector_locus {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Fin 2 → ZMod p) :=
  {v | v ≠ 0 ∧ ∃ c : ZMod p, A *ᵥ v = c • v}

theorem invariant_mul_scalar {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (μ : ZMod p) (hμ : μ ≠ 0) : matrix_vector_locus (A * scalar (Fin 2) μ) = matrix_vector_locus A := by
  have hA : ∀ v, (A * scalar (Fin 2) μ) *ᵥ v = μ • (A *ᵥ v) := by
    intro v
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, scalar_apply, mul_apply,
      diagonal_apply] <;> ring
  ext v
  simp only [matrix_vector_locus, Set.mem_ofPred_eq, hA]
  constructor
  · rintro ⟨wed_100, c, h⟩
    refine ⟨wed_100, μ⁻¹ * c, ?_⟩
    calc A *ᵥ v = μ⁻¹ • (μ • (A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ⁻¹ * c) • v := by rw [h, smul_smul]
  · rintro ⟨wed_100, c, h⟩
    exact ⟨wed_100, μ * c, by rw [h, smul_smul]⟩

noncomputable def matrix_coordinate_vector {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Fin 2 → ZMod p :=
  if h : (matrix_vector_locus A).Nonempty then h.some else 0

theorem chosen_matrix_mem {p : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : (matrix_vector_locus A).Nonempty) : matrix_coordinate_vector A ∈ matrix_vector_locus A := by
  simp only [matrix_coordinate_vector, h, ↓reduceDIte]
  exact h.some_mem

omit [NumberField F] in
theorem galois_matrix_action (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, galois_action_on_points W τ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (c : ZMod p) (wed_100 : g.1 *ᵥ v = c • v) :
    galois_action_on_points W τ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  rw [hg, wed_100]
  have hc : c • v = c.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hc, map_nsmul]
  exact (AddSubgroup.zmultiples (e v)).nsmul_mem (AddSubgroup.mem_zmultiples _) _

omit [NumberField F] in
theorem torsion_basis_order (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e) (v : Fin 2 → ZMod p)
    (wed_100 : v ≠ 0) : addOrderOf (e v) = p := by
  refine addOrderOf_eq_prime ?_ ?_
  · have h_loc_17970 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, h_loc_17970, map_zero]
  · intro h
    apply wed_100
    apply he.1
    rw [h, map_zero]

omit [NumberField F] in
theorem galois_image_of_prime_mod_three (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (h_arg_1565 : 5 ≤ p)
    (hp3 : p % 3 = 1) (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_points W σ (e v) = e (g.1 *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ)) :
    ∃ s : Finset (weierstrass_representation_space W), s.card ≤ 59 ∧ (∀ T ∈ s, addOrderOf T = p) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : weierstrass_representation_space W, p • R = 0 → (galois_action_on_points W (τ ^ 3) R).xRep = R.xRep) →
        (∃ R : weierstrass_representation_space W, p • R = 0 ∧ (galois_action_on_points W τ R).xRep ≠ R.xRep) →
          ∃ T ∈ s, galois_action_on_points W τ T ∈ AddSubgroup.zmultiples T := by
  classical
  obtain ⟨ω, hω⟩ := exists_number_field_cube_root p hp3
  set K := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G with hK
  let : Fintype (↥G ⧸ K) := Fintype.ofFinite _
  have hcard : Fintype.card (↥G ⧸ K) ≤ 60 := by
    rw [← Nat.card_eq_fintype_card]
    have hrel : Nat.card (↥G ⧸ K) = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G := rfl
    rw [hrel]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    omega
  set s0 : Finset (weierstrass_representation_space W) :=
    ((Finset.univ.erase (1 : ↥G ⧸ K)).filter
      (fun q => (matrix_vector_locus ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty)).image
      (fun q => e (matrix_coordinate_vector ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1)) with hs0
  have h_exists_28 : ∀ T ∈ s0, ∃ v ∈ matrix_vector_locus (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) , T = e v := by
    intro T hT
    rw [hs0, Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    rw [Finset.mem_filter] at hq
    have hm := chosen_matrix_mem hq.2
    exact ⟨_, ⟨hm.1, 1, by simp⟩, rfl⟩
  set s : Finset (weierstrass_representation_space W) := if s0.Nonempty then s0 else {e ![1, 0]} with hs
  have lie_weight_generator : ∀ T ∈ s, ∃ v ∈ matrix_vector_locus (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), T = e v := by
    intro T hT
    rw [hs] at hT
    split_ifs at hT with h
    · exact h_exists_28 T hT
    · rw [Finset.mem_singleton] at hT
      exact ⟨![1, 0], ⟨by simp, 1, by simp⟩, hT⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    split_ifs
    · calc s0.card ≤ _ := Finset.card_image_le
        _ ≤ (Finset.univ.erase (1 : ↥G ⧸ K)).card := Finset.card_filter_le _ _
        _ = Fintype.card (↥G ⧸ K) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ ≤ 59 := by omega
    · simp
  · intro T hT
    obtain ⟨v, wed_100, rfl⟩ := lie_weight_generator T hT
    exact torsion_basis_order W p e he v wed_100.1
  · intro τ hx _
    obtain ⟨g, h_le_7478, hg⟩ := hG τ
    obtain ⟨hei_103, hlo_156⟩ := torsion_action_matrix_criterion W p e he τ g hg hx
    obtain ⟨v, height_cons_one_le_sum, c, hvc⟩ := exists_eigenvector_of_diagonal_cube ω hω g.1 hei_103 hlo_156
    by_cases hz : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
      have szp_100 : ∀ w, g.1 *ᵥ w = μ • w := by
        intro w
        rw [← hμ]
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]
      have eva_108 : s.Nonempty := by
        rw [hs]
        split_ifs with h
        · exact h
        · exact Finset.singleton_nonempty _
      obtain ⟨T, hT⟩ := eva_108
      obtain ⟨w, -, rfl⟩ := lie_weight_generator T hT
      exact ⟨e w, hT, galois_matrix_action W p e τ g hg w μ (szp_100 w)⟩
    · set g' : ↥G := ⟨g, h_le_7478⟩
      set q : ↥G ⧸ K := (g' : ↥G ⧸ K)
      have tangent_size_one_of_height_axioms : q ≠ 1 := by
        intro h
        apply hz
        have hmem : g' ∈ K := (QuotientGroup.eq_one_iff g').mp h
        rw [hK, Subgroup.mem_subgroupOf] at hmem
        exact hmem
      obtain ⟨z, h_loc_22856⟩ := QuotientGroup.mk_out_eq_mul K g'
      have bounded_integral_weighted_coeff : ((z : ↥G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
        exact Subgroup.mem_subgroupOf.mp z.2
      obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp bounded_integral_weighted_coeff
      have hμ0 : μ ≠ 0 := by
        intro h0
        apply Units.ne_zero ((z : ↥G) : GL (Fin 2) (ZMod p))
        rw [← hμ, h0, map_zero]
      have h_le_214 : matrix_vector_locus ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1 = matrix_vector_locus g.1 := by
        rw [h_loc_22856, Subgroup.coe_mul, Units.val_mul, ← hμ]
        exact invariant_mul_scalar g.1 μ hμ0
      have eva_108 : (matrix_vector_locus ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty := by
        rw [h_le_214]
        exact ⟨v, height_cons_one_le_sum, c, hvc⟩
      have h_mem_2540 : e (matrix_coordinate_vector ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1) ∈ s0 := by
        rw [hs0, Finset.mem_image]
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨tangent_size_one_of_height_axioms, Finset.mem_univ _⟩, eva_108⟩, rfl⟩
      have hsn : s = s0 := by
        simp only [hs, show s0.Nonempty from ⟨_, h_mem_2540⟩, ↓reduceIte]
      have hm := chosen_matrix_mem eva_108
      rw [h_le_214] at hm
      obtain ⟨-, c', hc'⟩ := hm
      refine ⟨_, hsn ▸ h_mem_2540, ?_⟩
      exact galois_matrix_action W p e τ g hg _ c' hc'

end Corollaries_1.WeierstrassModel_2
