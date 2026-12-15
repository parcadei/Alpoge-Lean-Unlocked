import P.EventualLinearChangeHeightCriterion_M46262
import P.FgAdjoinAndIsTranscendenceBasis_M10022
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem mem_of_nat_mul_mem {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ mem_valuation_subring_of_over T) : a ∈ divisor_section_space_1 T := by
  have is_compatible_lie_extension : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (scalar_extension_condition_1.rat_cast_mem T _) (scalar_extension_condition_1.mem_field_of_mem_valuation_set h)

theorem reindex_fin_succ_apply (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : bounded_weighted_family_estimate w (finSuccEquiv n i) = w i := by simp [bounded_weighted_family_estimate]

theorem AuxiliaryPolynomialBounds.mono {I : PairedCoordinateIndices g M m} {c₀ : FiniteRelationWitnesses g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (cross_ratios_in_subfield g n m)} {Γ : Subgroup (GermExpressionBound (g + g))} {ρ : Bool → Γ →* GermExpressionBound g}
    (h : AuxiliaryPolynomialBounds I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : AuxiliaryPolynomialBounds I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    finite_set_condition_6 := fun w => let ⟨A, a, b⟩ := h.finite_set_condition_6 w; ⟨A, a.trans hR, b⟩ }

def addition_formula_derivatives (l : ℕ) (c₀ : FiniteRelationWitnesses g M) (q : EquivariantFiltrationFamily (g + g) (Fin m)) : (Fin m → ℂ) × (IntegralLieBracketBasis g → ℂ) × (IntegralLieBracketBasis g → ℂ) :=
  (q.2, bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes q), bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff q))

variable (G : GeneralPosition_1 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def GeneralPosition_1.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def GeneralPosition_1.a (a : IntegralLieBracketBasis g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def GeneralPosition_1.b (a : IntegralLieBracketBasis g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem specialization_eq_of_relations {c₀ : FiniteRelationWitnesses g M} {l : ℕ} {σ σ' : L ≃ₐ[matrix_submodule T] L} {p p' : cross_ratios_in_subfield g n m}
    (h : cross_ratio_specialization G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : cross_ratio_specialization G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    exists_residue_specialization (G.K T ξ) σ = exists_residue_specialization (G.K T ξ) σ' ↔ addition_formula_derivatives l c₀ p.2 = addition_formula_derivatives l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (matrix_submodule T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem evaluation_transfer_of_complex_tuple (hA : complex_tuple_arithmetic_condition) {g M : ℕ} (lv : Ari_100 g M) {c₀ : FiniteRelationWitnesses g M} {γ : GermExpressionBound g} (hγ : γ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h0 : number_field_evaluation_estimate M τ c₀ ≠ 0) (h' : τ' ∈ exi_130 g) (h_loc_23187 : number_field_evaluation_estimate M τ' c₀ ≠ 0)
    (e : bounded_doubled_coordinates l c₀ τ = bounded_doubled_coordinates l c₀ τ') : bounded_doubled_coordinates l c₀ (arithmeticAction_1 γ.1 τ) = bounded_doubled_coordinates l c₀ (arithmeticAction_1 γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' h_loc_23187).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem exists_normal_finite_index_congruence_subgroup {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* GermExpressionBound g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, congruent_at_prime N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* upper_half_plane_relation g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : upper_half_plane_relation g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem one_analytic_and_order_zero {d : Type} (r : ℝ) (y : d → ℂ) : complex_neighborhood_condition r y (fun _ => 1) ∧ rational_growth_condition (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem scale_le_double_power {X K e c ScaleDominates : ℕ} (hX : 2 ≤ X) (h : (ScaleDominates : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    ScaleDominates ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (ScaleDominates : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end SiegelGeometry.weighted_degree_sequence_condition
