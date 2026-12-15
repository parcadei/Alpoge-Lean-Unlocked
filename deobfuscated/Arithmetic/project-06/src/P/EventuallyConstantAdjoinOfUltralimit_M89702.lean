module
public import P.NormalizedWeightCoordinates_M93375
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.ModularTorsionValueSmul_M53456
public import P.NaturalNumberCondition_M11507

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace PrimeValuations.H
variable {P Q R : DifferentialGeneratingSystem} {σ ρ : ℂ ≃+* ℂ} {N : ℕ} {M M' : residue_ring_mod_nat N} {O : ValuationSubring ℂ}

theorem window_unit_ne_zero (P : DifferentialGeneratingSystem) : P.u ≠ 0 := fun z => upper_half_plane_value_ne_zero_1 P.τ (by rw [← P.scaled_ball_mean_le_integral, z]; simp)
theorem j_invariant_eq_lambda (P : DifferentialGeneratingSystem) : modular_discriminant P.τ = P.c₄ ^ 3 := by
  rw [DifferentialGeneratingSystem.c₄, div_pow, ← pow_mul, P.scaled_ball_mean_le_integral, upper_half_plane_function_eq_scaled_eisenstein, upper_half_plane_value_eq_discriminant, mul_pow, ← pow_mul,
    mul_div_mul_left _ _ (by simp), modular_discriminant]
theorem modular_discriminant_sub_eq_sq (P : DifferentialGeneratingSystem) : modular_discriminant P.τ - 1728 = P.c₆ ^ 2 := by
  have := upper_half_plane_value_ne_zero_1 P.τ
  rw [j_invariant_eq_lambda, DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆, div_pow, div_pow, ← pow_mul, ← pow_mul, P.scaled_ball_mean_le_integral, div_sub' this]
  congr 1; rw [upper_half_plane_value]; ring
theorem exists_prescribed_fraction_prefix (τ : ℍ) : ∃ P : DifferentialGeneratingSystem, P.τ = τ :=
  (IsAlgClosed.exists_pow_nat_eq (upper_half_plane_value τ) (n := 6) (by norm_num)).elim fun u h => ⟨⟨τ, u, h⟩, rfl⟩

theorem exists_nonzero_smul_of_common_image (g : SL(2, ℤ)) (P : DifferentialGeneratingSystem) : ∃ Q : DifferentialGeneratingSystem, Q.τ = g • P.τ ∧ ∀ N, 1 < N → Bou_100 (.refl ℂ) P Q N (dist_le_of_rare_residue_error N g.1) := by
  have d : (g.1 1 0 : ℂ) * P.τ + g.1 1 1 ≠ 0 := by simpa [denom] using denom_ne_zero g P.τ
  have a : upper_half_plane_function (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 4 * upper_half_plane_function P.τ := by
    have : ModularForm.E₄ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [upper_half_plane_function_eq_scaled_eisenstein, upper_half_plane_function_eq_scaled_eisenstein, this, mul_left_comm]; simp [denom, zpow_ofNat]
  have b : upper_half_plane_function_1 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 6 * upper_half_plane_function_1 P.τ := by
    have : ModularForm.E₆ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [eisenstein_six_normalization, eisenstein_six_normalization, this, mul_left_comm]; simp [denom, zpow_ofNat]
  refine ⟨⟨g • P.τ, ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 2 * P.u, by
    rw [mul_pow, P.scaled_ball_mean_le_integral, upper_half_plane_value, upper_half_plane_value, a, b]; ring⟩, rfl, fun N h => ⟨?_, ?_, by simp [det_approx_eq], fun v _ => ?_⟩⟩
  · simp only [DifferentialGeneratingSystem.c₄, a, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · simp only [DifferentialGeneratingSystem.c₆, b, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · have := Fact.mk h
    simp only [DifferentialGeneratingSystem.x, IterateUpperBound.multivariate_valuation_condition_holds N g, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]

theorem map_c_four_cube_ne_c_six_sq (h : WithoutComplexMultiplication_1 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have a : Nat.card {g : SL(2, ℤ) // g • P.τ = P.τ} ≤ 2 := (Set.ncard_le_ncard (s := {g | g • P.τ = P.τ})
    (t := {1, -1}) fun g k => by
      obtain ⟨n, e⟩ := h g.1 (by have := prescribed_local_factors_smul_2 g P.τ; rwa [k] at this)
      have := g.2
      rw [e, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at this
      rcases this with rfl | rfl
      exacts [.inl (Subtype.ext (by simpa using e)), .inr (Subtype.ext (by simpa using e))]).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  rw [natural_number_condition_1] at a
  exact ⟨fun z => by simp [j_invariant_eq_lambda, z] at a, fun z => by
    have := modular_discriminant_sub_eq_sq P
    rw [z, zero_pow two_ne_zero, sub_eq_zero] at this
    simp [this] at a⟩

theorem ext_of_tau_and_invariants (h : WithoutComplexMultiplication_1 P.τ) (e : Q.τ = P.τ) (a : Q.c₄ = P.c₄) (b : Q.c₆ = P.c₆) : Q = P := by
  obtain ⟨c, d⟩ := map_c_four_cube_ne_c_six_sq h
  have := window_unit_ne_zero P
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  simp only [DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆, div_eq_mul_inv] at a b c d
  rw [mul_right_inj' (left_ne_zero_of_mul c), _root_.inv_inj] at a
  rw [mul_right_inj' (left_ne_zero_of_mul d), _root_.inv_inj, pow_succ, a, pow_succ _ 2,
    mul_right_inj' (pow_ne_zero _ this)] at b
  subst b; rfl

theorem matrix_mul_vec_ne_zero (h : IsUnit M.det) {a} (ha : a ≠ 0) : M *ᵥ a ≠ 0 := fun z => ha (by
  rw [← one_mulVec a, ← nonsing_inv_mul _ h, ← mulVec_mulVec, z, mulVec_zero])

theorem bounded_correspondence_trans (h : Bou_100 σ P Q N M) (k : Bou_100 ρ Q R N M') : Bou_100 (σ.trans ρ) P R N (M' * M) :=
  ⟨(congrArg ρ h.1).trans k.1, (congrArg ρ h.2.1).trans k.2.1, det_mul M' M ▸ k.2.2.1.mul h.2.2.1, fun a ha =>
    (congrArg ρ (h.2.2.2 a ha)).trans ((k.2.2.2 _ (matrix_mul_vec_ne_zero h.2.2.1 ha)).trans (by rw [mulVec_mulVec]))⟩

theorem inverse_bounded_correspondence (h : Bou_100 σ P Q N M) : Bou_100 σ.symm Q P N M⁻¹ :=
  have u := isUnit_nonsing_inv_det _ h.2.2.1
  ⟨σ.symm_apply_eq.2 h.1.symm, σ.symm_apply_eq.2 h.2.1.symm, u, fun a ha => σ.symm_apply_eq.2 (by
    rw [h.2.2.2 _ (matrix_mul_vec_ne_zero u ha), mulVec_mulVec, mul_nonsing_inv _ h.2.2.1, one_mulVec])⟩

theorem map_modular_discriminant (h : Bou_100 σ P Q N M) : σ (modular_discriminant P.τ) = modular_discriminant Q.τ := by rw [j_invariant_eq_lambda, j_invariant_eq_lambda, map_pow, h.1]

theorem x_neg_eq_self (h : 1 < N) (P : DifferentialGeneratingSystem) (a) : P.x N (-a) = P.x N a := by
  have := Fact.mk h
  have := IterateUpperBound.multivariate_valuation_condition_holds N (-1) a P.τ
  rw [ModularGroup.SL_neg_smul, one_smul] at this
  simp [Matrix.map_neg, neg_mulVec] at this
  rw [DifferentialGeneratingSystem.x, DifferentialGeneratingSystem.x, this]

theorem pm (h : ∀ a, a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) : M = M' ∨ M = -M' := by
  have k : ∀ a, M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := fun a => by
    by_cases z : a = 0
    exacts [.inl (by simp [z]), h a z]
  by_contra! n
  obtain ⟨a, ha⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.1)
  obtain ⟨b, hb⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.2)
  rw [neg_mulVec] at hb
  rcases k (a + b) with e | e <;> rw [mulVec_add, mulVec_add] at e
  · exact ha (by rwa [(k b).resolve_right hb, add_left_inj] at e)
  · exact hb (by rwa [(k a).resolve_left ha, neg_add, add_right_inj] at e)

theorem correspondence_matrix_eq_or_neg (S : FilteredValuationUnit) (n : 1 < N) (h : Bou_100 σ P Q N M) (k : Bou_100 σ P Q N M') : M = M' ∨ M = -M' :=
  pm fun a ha => (S ⊤ N Q n trivial trivial _ (matrix_mul_vec_ne_zero h.2.2.1 ha)).2 _ (matrix_mul_vec_ne_zero k.2.2.1 ha) (by
    rw [← h.2.2.2 a ha, ← k.2.2.2 a ha, sub_self]; exact zero_mem _)

theorem normalized_weights_of_correspondence {p : ℕ} [Fact p.Prime] {φ A : residue_ring_mod_nat p} (S : FilteredValuationUnit) (cm : WithoutComplexMultiplication_1 P.τ) (h : preserves_edge_data σ P.τ φ)
    (k : Bou_100 σ P P p A) : NormalizedWeightCoordinates φ A := by
  obtain ⟨P₁, P₂, B, c, e1, e2, r, e⟩ := h
  have := window_unit_ne_zero P
  have := window_unit_ne_zero P₁
  have : Bou_100 σ P ⟨P₂.τ, P₂.u * σ (P.u / P₁.u), by
      rw [mul_pow, ← map_pow, div_pow, P.scaled_ball_mean_le_integral, P₁.scaled_ball_mean_le_integral, e1, div_self (upper_half_plane_value_ne_zero_1 _), map_one, mul_one,
        P₂.scaled_ball_mean_le_integral]⟩ p B := by
    simp only [Bou_100, DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆, DifferentialGeneratingSystem.x, mul_pow, ← div_div, e1] at r ⊢
    refine ⟨?_, ?_, r.2.2.1, fun a ha => ?_⟩
    · rw [← r.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.2.2 a ha, ← map_div₀]; congr 1; field_simp
  rw [ext_of_tau_and_invariants cm (by exact e2) (this.1.symm.trans k.1) (this.2.1.symm.trans k.2.1)] at this
  rcases correspondence_matrix_eq_or_neg S (Fact.out : p.Prime).one_lt k this with rfl | rfl
  exacts [⟨c, e⟩, ⟨c, by simp [e]⟩]

theorem bounded_correspondence_mod_factor {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {M : residue_ring_mod_nat (p * q)} (h : Bou_100 σ P Q _ M) :
    Bou_100 σ P Q p (M.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p * q) := ⟨(mul_pos hp hq).ne'⟩
  have v : ∀ z : ZMod (p * q), (z * q).val = (ZMod.castHom (dvd_mul_right p q) (ZMod p) z).val * q := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mul_right]
  have x : ∀ (P : DifferentialGeneratingSystem) (a : Fin 2 → ZMod (p * q)),
      P.x p (ZMod.castHom (dvd_mul_right p q) (ZMod p) ∘ a) = P.x _ ((q : ZMod (p * q)) • a) := fun P a => by
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    simp only [DifferentialGeneratingSystem.x, modular_torsion_value, scaled_period_vector, Pi.smul_apply, smul_eq_mul, mul_comm (q : ZMod (p * q)), v,
      Function.comp_apply]
    congr 2; push_cast; field_simp
  refine ⟨h.1, h.2.1, by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.2.2.1.map _, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := (ZMod.castHom_surjective (dvd_mul_right p q)).comp_left a
  rw [show ∀ f : ZMod (p * q) →+* ZMod p, M.map f *ᵥ (f ∘ a) = f ∘ (M *ᵥ a) from fun f =>
    funext fun i => (RingHom.map_mulVec f M a i).symm, x, x, h.2.2.2 _ fun z => ha (funext fun i => ?_), mulVec_smul]
  have := v (a i)
  rw [mul_comm (a i), show q * a i = 0 from congrFun z i] at this
  simpa [hq.ne'] using this

theorem value_group_bound_mul {a b : ℂ} (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem nonunit_or_nonunit_of_mul {a b : ℂ} (h : a * b ∈ O.nonunits) : a ∈ O.nonunits ∨ b ∈ O.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff, map_mul] at h ⊢
  by_contra! n
  exact h.not_ge (one_le_mul n.1 n.2)

theorem root_of_unity_eq_one {z : ℂ} {n : ℕ} (hn : (n : ℂ)⁻¹ ∈ O) (n0 : n ≠ 0) (h : z ^ n = 1) (k : z - 1 ∈ O.nonunits) : z = 1 := by
  by_contra e
  have nonpos_of_binary_coordinates : z ∈ O := by simpa using add_mem (O.nonunits_subset k) O.one_mem
  have s := (mul_eq_zero.1 ((geom_sum_mul z n).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 e)
  have := value_group_bound_mul hn (sum_mem (S := O.nonunits) (t := Finset.range n) (f := fun i => z ^ i - 1) fun i _ =>
    geom_sum_mul z i ▸ value_group_bound_mul (sum_mem fun _ _ => pow_mem nonpos_of_binary_coordinates _) k)
  simp [s, n0, ValuationSubring.mem_nonunits_iff] at this

def preserves_hypersurface (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (P : DifferentialGeneratingSystem) (N : ℕ) : Prop :=
  ∀ a, a ≠ 0 → σ (P.x N a) - P.x N a ∈ O.nonunits

theorem sta_101 (S : FilteredValuationUnit) (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) (c : P.c₄ ∈ O) (e : Q.τ = P.τ) (h : Bou_100 σ P Q N M)
    (i : preserves_hypersurface O σ P N) : (M ^ 6 = 1 ∨ M ^ 6 = -1) ∧ (Q = P ↔ M = 1 ∨ M = -1) := by
  have := Fact.mk n
  have u := window_unit_ne_zero P
  have z : (Q.u / P.u) ^ 6 = 1 := by rw [div_pow, Q.scaled_ball_mean_le_integral, P.scaled_ball_mean_le_integral, e, div_self (upper_half_plane_value_ne_zero_1 _)]
  have nonpos_of_binary_coordinates : Q.u / P.u ∈ O := (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le (n := 6) (by norm_num)).1
    (by rw [← map_pow, z, map_one])).le
  have k : ∀ a, a ≠ 0 → P.x N (M *ᵥ a) - Q.u / P.u * P.x N a ∈ O.nonunits := fun a ha => by
    have := window_unit_ne_zero Q
    convert value_group_bound_mul nonpos_of_binary_coordinates (i a ha) using 1
    rw [h.2.2.2 a ha]; simp only [DifferentialGeneratingSystem.x, e]; field_simp
  have d : ∀ m, IsUnit (M ^ m).det := fun m => det_pow M m ▸ h.2.2.1.pow m
  have w : ∀ m a, a ≠ 0 → P.x N ((M ^ m) *ᵥ a) - (Q.u / P.u) ^ m * P.x N a ∈ O.nonunits := fun m a ha => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (k _ (matrix_mul_vec_ne_zero (d m) ha)) (value_group_bound_mul nonpos_of_binary_coordinates ih) using 1
      rw [mulVec_mulVec, pow_succ']; ring
  have f : ∀ m, (Q.u / P.u) ^ m = 1 → M ^ m = 1 ∨ M ^ m = -1 := fun m r => pm fun a ha => by
    simpa using (S O N P n o c _ (matrix_mul_vec_ne_zero (d m) ha)).2 a ha (by simpa [r] using w m a ha)
  refine ⟨f 6 z, fun r => by simpa using f 1 (by simp [r, u]), fun r => ?_⟩
  have t : ∀ a, P.x N (M *ᵥ a) = P.x N a := fun a => by rcases r with r | r <;> simp [r, neg_mulVec, x_neg_eq_self n]
  have a0 : (![1, 0] : Fin 2 → ZMod N) ≠ 0 := by simp
  have a1 : (![0, 1] : Fin 2 → ZMod N) ≠ 0 := by simp
  have : Q.u / P.u = 1 := root_of_unity_eq_one (n := 6) (by
    convert mul_mem o (natCast_mem O N) using 1
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp; simp) (by norm_num) z ((nonunit_or_nonunit_of_mul (b := P.x N ![1, 0] - P.x N ![0, 1]) (by
      convert sub_mem (k _ a1) (k _ a0) using 1
      rw [t, t]; ring)).resolve_right fun m => by simpa using (S O N P n o c _ a0).2 _ a1 m)
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  obtain rfl : v = P.u := (div_eq_one_iff_eq u).1 this
  rfl

end PrimeValuations.H
