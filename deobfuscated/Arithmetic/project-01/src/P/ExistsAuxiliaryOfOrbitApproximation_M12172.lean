import P.EllipticRelationDescent_M71521
import P.FiniteInterCompactOfNoLine_M32568
import P.ExistsAffineGermFraction_M96300
import P.MemPeriodLatticeIff_M92043
import P.MonicSpecializationBound_M82119
import P.ScaleEqPeriodMatrixMulVec_M98801

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def period_preimage_subgroup (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (finite_place_lattice g).comap T.toAddMonoidHom

theorem mem_period_preimage_iff {a : V (Fin c)} : a ∈ period_preimage_subgroup T ↔ ∃ l, T a = exists_kernel_vector_or_bounded_multiplier l :=
  exists_congr fun _ => eq_comm

namespace PeriodMapCompatibility

theorem period_preimage_le_lattice (h : PeriodMapCompatibility Ω Ω' T) : period_preimage_subgroup T ≤ finite_place_lattice c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem period_subgroup_lift (h : PeriodMapCompatibility Ω Ω' T) (he : CompatibleSelfAdjointProjection Ω e) (δ₀ : δ ≠ 0)
    (exists_bounded_rational_representation : ∀ l, ∃ l', δ • e (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ period_preimage_subgroup T) ∧ ∀ b ∈ period_subgroup_transform (period_preimage_subgroup T), ∃ l, T b = e (exists_kernel_vector_or_bounded_multiplier l) := by
  let D := ((finite_place_lattice g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = exists_kernel_vector_or_bounded_multiplier l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (exists_bounded_rational_representation l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : derivation_coordinate_condition D x) : δ • x ∈ period_preimage_subgroup T := by
    refine mem_period_preimage_iff.2 (exists_lattice_preimage_of_integral_pairings fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • exists_kernel_vector_or_bounded_multiplier l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_right_2] at hn
    rw [sym_skew, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ sym_lattice_embedding l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := mem_lattice_of_integral_pairings le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, sym_smul_right_2] at hn ⊢
    rw [sym_skew, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem exists_auxiliary_of_orbit_approximation (h_mem_2487 : Adj_101 Ω) (h : PeriodMapCompatibility Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ period_preimage_subgroup T) (L : (FiniteRelationWitnesses (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (polynomial_level_bound c N * (finite_place_lattice c).relIndex (period_subgroup_transform (period_preimage_subgroup T))) ∧
      ∀ a, eval (L (exi_109 N Ω (T a))) Q = 0 := by
  have J₀ := (sq_rel_index_period_transform_le δ₀ h.period_preimage_le_lattice exponent).1
  obtain ⟨R, hR, hi⟩ := plane_point_data.exists_independent_homogeneous_family (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (finite_place_lattice c).relIndex (period_subgroup_transform (period_preimage_subgroup T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [polynomial_level_bound, mul_assoc]
  refine plane_point_data.exists_vanishing_of_eval_dependent (fun a => L (exi_109 N Ω (T a))) hR hi fun hi => ?_
  have form (u) := Wei_100.eval (N := N) (Ω := Ω) (x := fun a => L (exi_109 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (exi_109 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => exi_109 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => Wei_100.add) Wei_100.exists_bounded_local_ideal_expansion fun b _ =>
      (Wei_100.const _).mul (weighted_frame_generic_point h_mem_2487 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := periodic_germ_independence h.exi_130 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.period_preimage_le_lattice exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using DifferentiablePointGerm.witt_filtration_finset_prod h.exi_130 (α := Unit) (fun _ => h_mem_2487) (fun _ => (form u).integral_of_derivation_valuation_bounds)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := mem_period_preimage_iff.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [trdeg_of_independent_coordinate_polynomials, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem period_map_frame_transfer (h_mem_2487 : Adj_101 Ω) (h : PeriodMapCompatibility Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ period_preimage_subgroup T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, Wei_100 N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : period_preimage_subgroup T ≤ H)
    (finite : (period_preimage_subgroup T).relIndex H ≠ 0) : (period_preimage_subgroup T).relIndex H ≤
      polynomial_level_bound c N * (finite_place_lattice c).relIndex (period_subgroup_transform (period_preimage_subgroup T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.exists_lattice_embedding_with_scale h_mem_2487 hN N₀ δ₀ fun l => mem_period_preimage_iff.1 (exponent l)
  obtain ⟨P, hP⟩ := h.exi_130.exists_continuous_linear_equiv_uniformization
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (eve_101 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = period_preimage_subgroup T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, mem_period_preimage_iff,
      smul_right_inj N₁]
  have exists_theta_mem_mul_with_smul_identity (z) : ∃ a, z = eve_101 Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (period_preimage_subgroup T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.elliptic_relation_descent (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ exi_109 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.exists_auxiliary_of_orbit_approximation h_mem_2487 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_smul_of_homogeneous_ternary hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right infinite_place_bounds_1]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := h_mem_2487.is_unit_of_specialized_block_matrix hN N₀ (F := F) (by simpa using (hS F hF).integral_of_derivation_valuation_bounds) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ exi_109 N Ω a := hs.trans (funext fun a => by simp [dotProduct, generic_point_eq_orbit_eval h_mem_2487])
    exact k s hF

end PeriodMapCompatibility

theorem finite_matrix_identity : integer_matrix_condition_5 := by
  intro g N Ω H S h_mem_2487 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound continuous_const
  have period (l) : (N : ℝ) • exists_kernel_vector_or_bounded_multiplier l ∈ H := (hH _).2 fun F hF => by
    simpa [trdeg_of_independent_coordinate_polynomials, ex_pow_succ_ne_zero, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v wed_100 t => (smul_smul t s v).symm ▸ wed_100 _ }
  obtain ⟨e, he, hW⟩ := exists_compatible_projection h_mem_2487 W fun v wed_100 w hw t => (hH _).2 fun F hF =>
    DifferentiablePointGerm.homogeneous_smul_eq_zero (hS F hF).integral_of_derivation_valuation_bounds hw (fun s => (hH _).1 (wed_100 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (exists_kernel_vector_or_bounded_multiplier l - e (exists_kernel_vector_or_bounded_multiplier l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.monic_specialization_bound fun K hK => by
    refine ((finite_inter_compact_of_no_line (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v wed_100 => ((hW v).2 fun t => (wed_100 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (wed_100 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have exists_bounded_rational_representation (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [weierstrass_p_add, period_pair_smul_1, period_pair_smul_1, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.one_sub_block_diagonal.exists_period_map h_mem_2487 δ₀ exists_bounded_rational_representation
  obtain ⟨exponent, dual⟩ := hT.period_subgroup_lift he.one_sub_block_diagonal δ₀ exists_bounded_rational_representation range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : period_preimage_subgroup T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relative_index_ne_zero δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v wed_100 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using wed_100 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, sym_skew, sym_zero_1, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.period_map_frame_transfer h_mem_2487 hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := sq_rel_index_period_transform_le δ₀ hT.period_preimage_le_lattice exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (period_preimage_subgroup T).relIndex H' ≤ polynomial_level_bound g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold polynomial_level_bound
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := mem_period_preimage_iff.1 (nsmul_mem ((period_preimage_subgroup T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end NumberFieldEmbeddings_1
