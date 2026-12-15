import P.MatrixConditionOfLevelBound_M55969

namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open Eff_100 NumberField Module Height IdealMatrices in
theorem exists_bounded_hom_family : ∀ (n : ℕ) (K : Equ_100) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (compatible_group_actions K →* G), S.card ≤ field_size_bound_3 n ∧ ∀ ρ : compatible_group_actions K →* G,
      (∃ Z : Finset Alg_100, ∀ s : compatible_group_actions K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w) (s : compatible_group_actions K), n < E.p → padic_automorphism_condition E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold field_size_bound_3
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((hom_family_extension_degree_bound n * hom_family_extension_degree_bound n) ^ hom_family_extension_degree_bound n *
    2 ^ hom_family_extension_degree_bound n * hom_family_extension_degree_bound n ^ hom_family_extension_degree_bound n) (hom_family_extension_degree_bound n + 1))
  rw [← tuple_height_weight] at c
  let ι : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : compatible_group_actions K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : compatible_group_actions K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := eventual_tagged_matrix_preservation hK hG h u
  have mem (s : compatible_group_actions K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := exists_bounded_integer_relation_1 (ι.comp (s.1.toRingHom.comp (algebraMap L Alg_100))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : compatible_group_actions K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : compatible_group_actions K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_le_817⟩ := q' s
  rw [z₂, h_le_817, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem frame_index_condition.exists_finite_polarization_matrices (s : frame_index_condition β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ),
      (∀ g, (R g).card ≤ extension_degree_sum_bound β S k) ∧ uniformization_principle β n fun {_ _ _ g} F =>
        ∀ E, IsPolarizationOfExponent F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧ matrix_correspondence F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.period_height_of_matrix_condition k) log_height_le_of_orbit_approximation
  obtain ⟨M, e, M₀, h_loc_9582, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * differential_dimension_bound g = M g) ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, differential_dimension_bound g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold differential_dimension_bound; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    number_field_degree_bound_5 (β + M g + k.factorial) + field_size_bound_1 β S k + (g + g + 1 + M g) = Y g := ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, number_field_matrix_bound g (M g) (3 ^ (height_error_term (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g) ≤
      extension_degree_sum_bound β S k := fun g o => by
    simp only [extension_degree_sum_bound, e, y]
    exact Finset.single_le_sum (f := fun g => number_field_matrix_bound g (M g) (3 ^ (height_error_term (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize extension_degree_sum_bound β S k = B, field_size_bound_1 β S k = G, height_error_term = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    uniform_algebraic_period_height_bound (M₀ g) (h_loc_9582 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => exists_bounded_cover_list (R g ×ˢ Finset.univ)
    fun x y t => period_residue_condition.plane_interpolation_bound (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, eve_101, f⟩ := exists_nonsingular_period_approximation F.flat_graded_frame hE.alternating hE.positive
  obtain ⟨E', hle_121⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hle_121]
  have cast (m : polynomial_map_family_condition _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ period_matrix_1 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← eve_101, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : lattice_matrix_condition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, matrix_mul_scalar_comm k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((period_matrix_1 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.exp_parameter_spec Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.exists_common_field_of_definition k₀ (M₀ (Eff_100.dim A)) (h_loc_9582 _) hb hg good F.exp_parameter_spec
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_of_log_height_le_1 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.exi_130
      (small.mono (y _ ▸ le_add_right le_add_self)) (theta_matrix_relation_refl _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (period_matrix_compatibility_2 d (eve_101 ▸ F.flat_graded_frame) f i t u)

open Eff_100
open private exists_bounded_power_expansion power_expansion_eq_one Com_100.padic_action_reduction matrix_correspondence.mul matrix_correspondence.exi_104 integral_matrix_pair_comp
  reduction_intertwines_product from P.ExistsAnalyticInverseAdd_M27204

theorem frame_index_condition.fiber_count_rigidity (s : frame_index_condition β n S) : ∀ g ≤ β, uniform_field_bound g (min β n) n (field_size_bound β n S) := by
  classical
  unfold field_size_bound
  intro g hg K _ A hd hD hA good
  obtain ⟨h_loc_17078, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := residue_matrix_bound_1 K
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Alg_100) (M := ℂ)).toRingHom
  have F : ∀ i, Com_100 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.exists_finite_polarization_matrices (field_degree_bound_1 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := exists_bounded_hom_family (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.polarization_single_add_sub K (A i) e g (F i) h_loc_17078 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha coefficient_linear_map_3 h_le_267 using fun i => p K (A i) e g (F i) h_loc_17078 hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, exists_bounded_power_expansion (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z int_109 s hs => power_expansion_eq_one (hb i) (int_109 s hs))
    fun w E s hp hs => power_expansion_eq_one (hb i) (Com_100.padic_action_reduction (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, eva_108, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, exists_bounded_power_expansion (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_loc_16547⟩ := Prod.mk.inj heq
  have lin : matrix_correspondence (F i).complex (F i').complex (b i' * a i) :=
    matrix_correspondence.mul (matrix_correspondence.exi_104 (coefficient_linear_map_3 i') (hb i')) (hxx ▸ coefficient_linear_map_3 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_le_267 i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_le_267 i]
  obtain ⟨conj, iso⟩ := number_field_matrix_spec K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_loc_24047, cf'⟩ := conj s
    rwa [integral_matrix_pair_comp (hE i) (Nat.factorial_ne_zero _) inv lin h_loc_24047 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (reduction_intertwines_product (hb i) (hb i') h_loc_16547 s)] at cf'
  exact ⟨i, i', eva_108, u, φ, hφ⟩

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition
