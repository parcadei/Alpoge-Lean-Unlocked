import P.MatrixBoundsOfEntrywiseApprox_M26835
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.EventuallyRingHom
open NumberField Finset
open Module (finrank)
open E (Equ_100)
open indexed_polynomial_row.EventuallyRingHom (exists_complex_automorphism_between_embeddings)
variable {K : Type} [Field K]
variable {l : ℕ} [hl : Fact l.Prime]
theorem scalar_extension_of_scale [PolynomialMethods.T.Sc] : finite_scale_index.finitary_prime_condition.T.scalar_extension_property := by
  classical
  refine ⟨Fintype.card (ZMod 8 × Prop × Prop → Prop), fun f => ?_⟩
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := finite_place_sum_bound (2 ^ f)
  obtain ⟨r, r1, r2⟩ : ∃ r : P → ℂ, (∀ p, r p * r p = (p : ℕ)) ∧ ∀ p, starRingEnd ℂ (r p) = r p :=
    ⟨fun p => (√(p : ℕ) : ℝ), fun p => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast], fun _ => Complex.conj_ofReal _⟩
  have fd := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range r) (Set.forall_mem_range.2 fun p =>
    IsIntegral.of_pow two_pos (by rw [sq, r1]; exact isIntegral_natCast _))
  have : NumberField (IntermediateField.adjoin ℚ (Set.range r)) := { to_finiteDimensional := fd }
  have m : ∀ p, r p ∈ IntermediateField.adjoin ℚ (Set.range r) := fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have ind : ∀ E : Subfield ℂ, (∀ p, r p ∈ E) → ∀ z ∈ IntermediateField.adjoin ℚ (Set.range r), z ∈ E := fun E h z c =>
    IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by
      rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ _).2 (Set.range_subset_iff.2 h) c
  have s := fun (σ : ℂ ≃+* ℂ) p => exists_combined_theta_data σ.toRingHom (r1 p) (r1 p)
  refine ⟨_, _, adjoin_image_eq_top_of_base_change (a := 2 ^ f) (S := Set.range r) (by
    rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans_eq (by simp [p2])) (Set.forall_mem_range.2 fun p : P =>
      exists_close_square_root (p := (p.1 : ℕ)) (H := 2 ^ 2 ^ f) (by simpa using r1 p) (by exact_mod_cast projection_eq_of_bracket_eq_zero p p.2)), fd, (Nat.pow_le_pow_iff_right one_lt_two).1 (p2.symm.trans_le (integral_coordinate_specialization (fun _ c => p1 c) (fun p => ⟨_, m p⟩)
    fun p => Subtype.ext (r1 p))), fun z c σ => ⟨ind ((IntermediateField.adjoin ℚ (Set.range r)).toSubfield.comap σ.toRingHom)
      (fun p => Subfield.mem_comap.2 ((s σ p).elim (fun e => e.symm ▸ m p) fun e => e.symm ▸ neg_mem (m p))) z c,
    ind ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) r2 z c⟩, fun l _ v => ?_⟩
  let cl : P → ZMod 8 × Prop × Prop := fun p => ((p : ℕ), (p : ℕ) = l, quadraticChar (ZMod l) (p : ℕ) = 1)
  have k : ∀ σ, v.DirectSumDecomposition σ → ∀ p, σ (r p) = r p ↔ ∃ q, cl q = cl p ∧ σ (r q) = r q := fun σ h p =>
    ⟨fun c => ⟨p, rfl, c⟩, fun ⟨q, c, d⟩ => by
      obtain ⟨y, w⟩ := mab_100 (l := l) (p1 q.2) (p1 p.2) (congrArg (·.1) c) (iff_of_eq (congrArg (·.2.1) c))
        (iff_of_eq (congrArg (·.2.2) c))
      have := fixed_of_padic_approximation v h (r := r q * r p) (by rw [mul_mul_mul_comm, r1, r1, Nat.cast_mul]) w
      rw [map_mul, d] at this
      exact mul_left_cancel₀ (left_ne_zero_of_mul ((r1 q).trans_ne (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero (p1 q.2))))) this⟩
  refine (exists_etale_factorization_1 (fun (σ : ℂ ≃+* ℂ) c => ∃ q, cl q = c ∧ σ (r q) = r q) v.DirectSumDecomposition).imp fun _ e => ⟨e.1, fun σ h => (e.2 σ h).imp
    fun τ c => ⟨c.1, ind (σ.toRingHom.eqLocusField τ.toRingHom) fun p => ?_⟩⟩
  have := (k τ c.2.1 p).trans ((iff_of_eq (congrFun c.2.2 (cl p))).trans (k σ h p).symm)
  by_cases d : σ (r p) = r p
  · exact d.trans (this.2 d).symm
  · exact ((s σ p).resolve_left d).trans ((s τ p).resolve_left (mt this.1 d)).symm
end finite_scale_index.finitary_prime_condition.EventuallyRingHom
