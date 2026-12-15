module
public import P.JacobianSystem_M69832
public import P.WeightedComponentMemSpan_M36268

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

variable {g M s : ℕ} (T : FramedConeData g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.weighted_norm_mul_le d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_mem_1469 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_loc_8800 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (hlo_136 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def polynomial_cone : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    eventually_filtration_succ_eq := fun G hG m => w_arith.AnalyticHypotheses.weighted_component_mem_span_1 _ f hf hG m
    integral := hq
    section_mem_ring_of_prime_power_window := fun α i => Ideal.subset_span (h_mem_1469 α i)
    Δ := Δ
    polynomial_family_spec := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.polynomial_family_spec α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    mul_right_compatibility := h_loc_8800
    span := fun α G hG => by
      have h := hlo_136 α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem lattice_theta_function_of_mem_ideal (hI : ∀ j, f j ∈ T.cone.I) :
    (polynomial_cone T f Δ hf hq h_mem_1469 hΔ h_loc_8800 hlo_136).LatticeThetaFunction g M := by
  obtain ⟨hk, index_equiv_3, frame_equiv, value, c, hc, h_loc_17422⟩ := T.lattice_theta_of_framed_cone
  refine ⟨hk, index_equiv_3, frame_equiv, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := h_loc_17422 τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem degree_and_coeff_le_pow {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : Bounded_1 s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem exists_monic_bounded_relation (h : FramedConeSizeBound T s) (hfb : ∀ j, Bounded_1 s (f j)) (h_loc_12244 : ∀ α, Bounded_1 s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ height_polynomial_bound s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (polynomial_cone T f Δ hf hq h_mem_1469 hΔ h_loc_8800 hlo_136).jacobian_level_condition (2 ^ (s + matrix_size_bound_3 g)) := by
  choose q hqm h_loc_18040 h_mem_1694 using hqb
  have hsS : s ≤ 2 ^ (s + matrix_size_bound_3 g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (Der_100 g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have h_loc_13319 := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.index_equiv_3]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.frame_equiv]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, h_mem_1694 y, (h_loc_18040 y).1.trans hsS,
    fun k => degree_and_coeff_le_pow _ ((h_loc_18040 y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.deg_101.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => degree_and_coeff_le_pow _ (h.filtered_piece_le_homogeneous_image.1 f), fun α => degree_and_coeff_le_pow _ (h_loc_12244 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact degree_and_coeff_le_pow _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := h_mem_1469 α i
    have hb := degree_and_coeff_le_pow (matrix_size_bound_3 g) (hfb j)
    rw [hj] at hb
    exact hb

end w_arith.AbelianHeights_1.PolynomialRelations_11
