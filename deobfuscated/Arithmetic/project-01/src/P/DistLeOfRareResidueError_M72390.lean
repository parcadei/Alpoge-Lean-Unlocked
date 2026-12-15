import P.EvalWeightedHomogeneousScale_M59189

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev dist_le_of_rare_residue_error (N : ℕ) : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem congruent_iff_eq_add_smul {N : ℕ} {A B : upper_half_plane_relation g ℤ} : congruent_at_prime N A B ↔ dist_le_of_rare_residue_error N A = dist_le_of_rare_residue_error N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem exists_nonzero_smul_of_common_image {D : ℤ} {Z : upper_half_plane_relation g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem ad_mul_vec_eq_zero_map {N : ℕ} {A : upper_half_plane_relation g ℤ} : dist_le_of_rare_residue_error N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => exists_nonzero_smul_of_common_image fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def exists_kernel_vector_or_bounded_multiplier (𝔩 : Lie g) : Submodule ℤ (upper_half_plane_relation g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem exists_nsmul_mem_lattice_span {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : upper_half_plane_relation g ℤ} (h : exists_derivation_over_algebraic_extension (c • A) ∈ 𝔩) : exists_derivation_over_algebraic_extension A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (rational_matrix_int_smul c A ▸ h)

theorem lattice_finrank_eq_lie_finrank (𝔩 : Lie g) : Module.finrank ℤ (exists_kernel_vector_or_bounded_multiplier 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (exists_kernel_vector_or_bounded_multiplier 𝔩)
  let f : exists_kernel_vector_or_bounded_multiplier 𝔩 →ₗ[ℤ] upper_half_plane_relation g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (exists_kernel_vector_or_bounded_multiplier 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (integral_matrix_transform_injective h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := eval_weighted_homogeneous_scale A
      have hB : exists_derivation_over_algebraic_extension B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (upper_half_plane_relation g (ZMod N)) :=
  ((dist_le_of_rare_residue_error N).toAddMonoidHom.comp (exists_kernel_vector_or_bounded_multiplier 𝔩).subtype.toAddMonoidHom).range

theorem card_lam_eq_pow_finrank {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← lattice_finrank_eq_lie_finrank, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => ad_mul_vec_eq_zero_map.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, exists_nsmul_mem_lattice_span (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem adjoin_generator_comparison {u u' : ℕ → upper_half_plane_relation g ℤ} {𝔩 h_arg_6425 : Lie g} (h : ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1)
    (hc : FinitePrefixPermutation u (optional_place_transition 𝔩) (optional_place_transition h_arg_6425)) (hr : Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩) :
    FinitePrefixPermutation u' (optional_place_transition h_arg_6425) (optional_place_transition 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := congruent_iff_eq_add_smul.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨dist_le_of_rare_residue_error N (u N) * x * dist_le_of_rare_residue_error N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show dist_le_of_rare_residue_error N B = dist_le_of_rare_residue_error N (u N) * dist_le_of_rare_residue_error N A * dist_le_of_rare_residue_error N (u' N) from ?_⟩
      rw [← map_mul, congruent_iff_eq_add_smul.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N h_arg_6425))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => dist_le_of_rare_residue_error N (u' N) * z.1 * dist_le_of_rare_residue_error N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (dist_le_of_rare_residue_error N (u' N)) (dist_le_of_rare_residue_error N (u N)), mul_one] using this),
      by rw [card_lam_eq_pow_finrank hN, card_lam_eq_pow_finrank hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, congruent_iff_eq_add_smul.2 ?_⟩
  rw [map_mul, map_mul, ← show dist_le_of_rare_residue_error N (u N) * dist_le_of_rare_residue_error N A * dist_le_of_rare_residue_error N (u' N) = dist_le_of_rare_residue_error N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem translated_fraction_normalization {N : ℕ} {A B Y : upper_half_plane_relation g ℤ} (h : (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B) * exists_derivation_over_algebraic_extension Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← germ_value_mul, ← germ_value_mul, trace_extension, trace_extension,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem transfer_lie_bounds {N : ℕ} {a a' x x' y y' : upper_half_plane_relation g ℤ} (h : congruent_at_prime N (a' * a) 1) (hx : congruent_at_prime N (a * x) (x' * a))
    (hy : congruent_at_prime N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [congruent_iff_eq_add_smul, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (dist_le_of_rare_residue_error N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (dist_le_of_rare_residue_error N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem shifted_commutator_sandwich_eq_zero : coordinate_field := fun g u u' 𝔩 h_arg_6425 h hc hr => by
  refine ⟨adjoin_generator_comparison h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, cartan_type_d_apply⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨differential_field_condition_11, dot_product_singleton_words, ist_100⟩ := cartan_type_d_apply A'
  obtain ⟨constantZero_1, m0, zero_dependent_over_transport⟩ := dX (u' D * A' * u D)
  obtain ⟨vector_submodule_of_matrix, m1, c1⟩ := hc D hD constantZero_1 m0
  have padic_field_derivation : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have ad_cube_apply_eq_ad_apply : (X : ℤ) • differential_field_condition_11 ∈ exists_kernel_vector_or_bounded_multiplier h_arg_6425 := Submodule.smul_mem _ _ dot_product_singleton_words
  have mZ := sub_mem ad_cube_apply_eq_ad_apply (Submodule.smul_mem (exists_kernel_vector_or_bounded_multiplier h_arg_6425) (D : ℤ) (x := vector_submodule_of_matrix) m1)
  obtain ⟨W, hW⟩ := exists_nonzero_smul_of_common_image (D := D) (Z := (X : ℤ) • differential_field_condition_11 - (D : ℤ) • vector_submodule_of_matrix) fun i j => by
    obtain ⟨Y', mY', h_loc_2206⟩ := cartan_type_d_apply (single j i 1)
    obtain ⟨Y, measure_normalization_constant, weierstrass_coordinate_data⟩ := adjoin_generator_comparison h hc hr D hD Y' mY'
    have e1 := translated_fraction_normalization (h_loc_2206 _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← translated_fraction_normalization (ist_100 _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' padic_field_derivation] at e1
    have e2 := transfer_lie_bounds (x := u' D * A' * u D) (x' := A') (h D hD) (congruent_iff_eq_add_smul.2 (by
      have h1 := congruent_iff_eq_add_smul.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) weierstrass_coordinate_data
    convert dvd_sub (e2.mul_left X) (transfer_lie_bounds (h D hD) c1 weierstrass_coordinate_data) using 1
    rw [e1, ← translated_fraction_normalization (zero_dependent_over_transport _ measure_normalization_constant)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨vector_submodule_of_matrix + W, exists_nsmul_mem_lattice_span padic_field_derivation (hW ▸ ad_cube_apply_eq_ad_apply), fun Y hY => ?_⟩
  replace hW := congrArg exists_derivation_over_algebraic_extension hW
  rw [rational_matrix_int_smul, rational_matrix_int_smul, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, ist_100 Y hY, smul_zero]

end SiegelGeometry.finite_place_chordal_distance_properties.T
