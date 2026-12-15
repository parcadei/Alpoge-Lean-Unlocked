import P.IsTranscendenceBasisSumElim_M75207
import P.ExistsRingMapsWithNilpotentImages_M85509
import P.PairingRadicalEqZero_M95035
import P.SiegelZilberPinkHeightBound_M91952
import P.CoefficientNormEstimate_M19542

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.LevelFieldConditions
section
open LieAlgebra LieModule
open Module (End)
variable {K L M κ : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {H : LieSubalgebra K L} [Fintype κ] (b : Basis κ H)

omit [CharZero K] in
theorem gen {p : L → Prop} (z : p 0) (a : ∀ x y, p x → p y → p (x + y) ∧ p ⁅x, y⁆) (s : ∀ (c : K) x, p x → p (c • x))
    (e : ∀ i, p (b.e i)) (f : ∀ i, p (b.f i)) (x : L) : p x :=
  let S : LieSubalgebra K L :=
    { carrier := {x | p x}
      add_mem' := fun u v => (a _ _ u v).1
      zero_mem' := z
      smul_mem' := s
      lie_mem' := fun u v => (a _ _ u v).2 }
  (LieSubalgebra.lieSpan_le (K := S)).2 (Set.union_subset (Set.range_subset_iff.2 e) (Set.range_subset_iff.2 f))
    (b.span_ef.ge trivial)

omit [CharZero K] in
theorem exists_ring_maps_with_nilpotent_images (c : κ → K) {μ : κ → K} {w : M} (h : ∀ j, ⁅b.h j, w⁆ = μ j • w) :
    ⁅∑ j, c j • b.h j, w⁆ = (∑ j, c j * μ j) • w := by
  simp only [sum_lie, smul_lie, h, Finset.sum_smul, mul_smul]

theorem ht : ∃ c : κ → K, ∀ i, ∑ j, c j * b.A i j = 1 := by
  classical
  obtain ⟨c, e⟩ := (Matrix.mulVec_surjective_iff_isUnit (A := (Int.castRingHom K).mapMatrix b.A)).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (by
      rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 b.nondegen)))) 1
  exact ⟨c, fun i => (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (congrFun e i)⟩

omit [CharZero K] in
theorem valuation_of_directional_difference {t x : L} {u : M} {c d : K} (p : ⁅t, x⁆ = c • x) (q : ⁅t, u⁆ = d • u) : ⁅t, ⁅x, u⁆⁆ = (d + c) • ⁅x, u⁆ := by
  rw [leibniz_lie, p, q, smul_lie, lie_smul, add_comm, add_smul]

variable {A : End K M} (st : ∀ P : LieSubmodule K L M, ∀ v ∈ P, A v ∈ P) (cm : ∀ (x : L) v, A ⁅x, v⁆ = ⁅x, A v⁆)
include st cm
theorem top {w : M} (e : ∀ i, ⁅b.e i, w⁆ = 0) {μ : κ → K} (h : ∀ i, ⁅b.h i, w⁆ = μ i • w) : ∃ s : K, s • w = A w := by
  obtain ⟨c, hc⟩ := ht b
  let N : Submodule K M := sInf {P | w ∈ P ∧ ∀ i, ∀ u ∈ P, ⁅b.f i, u⁆ ∈ P}
  have n1 : w ∈ N := Submodule.mem_sInf.2 fun _ p => p.1
  have power_growth_estimate_of_le_pow : ∀ i, ∀ u ∈ N, ⁅b.f i, u⁆ ∈ N := fun i u m => Submodule.mem_sInf.2 fun P p => p.2 i u (Submodule.mem_sInf.1 m P p)
  have k : ∀ x : L, ⁅x, w⁆ ∈ N → (∀ i, ∀ u ∈ N, ⁅⁅x, b.f i⁆, u⁆ ∈ N) → ∀ u ∈ N, ⁅x, u⁆ ∈ N := fun x p q u m =>
    (Submodule.mem_sInf.1 m (N ⊓ N.comap (toEnd K L M x)) ⟨⟨n1, p⟩, fun i u r => ⟨power_growth_estimate_of_le_pow i u r.1,
      show ⁅x, ⁅b.f i, u⁆⁆ ∈ N by rw [leibniz_lie]; exact add_mem (q i u r.1) (power_growth_estimate_of_le_pow i _ r.2)⟩⟩).2
  have polynomial_bound_by_sixth_power : ∀ j, ∀ u ∈ N, ⁅b.h j, u⁆ ∈ N := fun j => k _ (by rw [h]; exact N.smul_mem _ n1) fun i u m => by
    rw [b.lie_h_f, zsmul_lie]; exact zsmul_mem (power_growth_estimate_of_le_pow i u m) _
  have eight_mul_sq_le_add_three_cube : ∀ j, ∀ u ∈ N, ⁅b.e j, u⁆ ∈ N := fun j => k _ (by rw [e]; exact zero_mem _) fun i u m => by
    rcases eq_or_ne j i with rfl | d
    · rw [(b.sl2 j).lie_e_f]; exact polynomial_bound_by_sixth_power j u m
    · rw [b.lie_e_f_ne j i d, zero_lie]; exact zero_mem _
  have mixed_sum_le_cube := gen b (p := fun x => ∀ u ∈ N, ⁅x, u⁆ ∈ N) (fun u _ => by rw [zero_lie]; exact zero_mem _)
    (fun x y p q => ⟨fun u m => by rw [add_lie]; exact add_mem (p u m) (q u m),
      fun u m => by rw [lie_lie]; exact sub_mem (p _ (q u m)) (q _ (p u m))⟩)
    (fun c x p u m => by rw [smul_lie]; exact N.smul_mem c (p u m)) eight_mul_sq_le_add_three_cube power_growth_estimate_of_le_pow
  have t1 := exists_ring_maps_with_nilpotent_images b c h
  have t2 : ∀ i, ⁅∑ j, c j • b.h j, b.f i⁆ = (-1 : K) • b.f i := fun i => by
    rw [exists_ring_maps_with_nilpotent_images b c (μ := fun j => -b.A i j) fun j => by rw [b.lie_h_f, ← Int.cast_smul_eq_zsmul K, Int.cast_neg], ← hc i]
    simp
  generalize ∑ j, c j • b.h j = t at t1 t2
  generalize ∑ j, c j * μ j = ν at t1
  let E := (toEnd K L M t).eigenspace
  let Q := ⨆ k : ℕ, E (ν - (k + 1))
  have q : ∀ i (k : ℕ), E (ν - k) ≤ Q.comap (toEnd K L M (b.f i)) := fun i k u m => le_iSup (fun k : ℕ => E (ν - (k + 1))) k
    (End.mem_eigenspace_iff.2 ((valuation_of_directional_difference (t2 i) (End.mem_eigenspace_iff.1 m)).trans (congrArg (· • _) (by ring))))
  obtain ⟨_, m, u, m', z⟩ := Submodule.mem_sup.1 (Submodule.mem_sInf.1 (st ⟨N, fun {x u} => mixed_sum_le_cube x u⟩ w n1) ((K ∙ w) ⊔ Q)
    ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self w), fun i u m => Submodule.mem_sup_right
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (q i 0 (End.mem_eigenspace_iff.2 (by simpa using t1))))
        (iSup_le fun k => by simpa using q i (k + 1)) m)⟩)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  have : u = 0 := Submodule.disjoint_def.1 (End.eigenspaces_iSupIndep (toEnd K L M t) ν) u
    (End.mem_eigenspace_iff.2 (by
      rw [eq_sub_of_add_eq' z, toEnd_apply_apply, lie_sub, lie_smul, ← cm, t1, map_smul, smul_sub, smul_comm]))
    ((iSup_le fun k => le_iSup₂_of_le (ν - (k + 1)) (mt sub_eq_self.1 (Nat.cast_add_one_ne_zero k)) le_rfl : Q ≤ _) m')
  exact ⟨s, by rw [← z, this, add_zero]⟩

include b in
theorem exists_base_coordinates_of_galois_stable_line [IsAlgClosed K] [FiniteDimensional K L] [FiniteDimensional K M] (z : ∀ t : L, (∀ x : L, ⁅t, x⁆ = 0) → t = 0)
    (φ : K →+* K) (f : L →+ L) (g : M →+ M) (f1 : Function.Surjective f) (f2 : ∀ (c : K) x, ∃ d : K, f (c • x) = d • f x)
    (map_ring_bifiltration_exp_mul_exp : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (lie_bracket_matrix_intertwine : ∀ t ∈ H, ∀ (c : K) x, ⁅t, x⁆ = c • x → ⁅t, f x⁆ = c • f x)
    (g1 : Function.Injective g) (g2 : ∀ c v, g (c • v) = φ c • g v) (lift_compatibility_of_intertwining : ∀ x v, ⁅x, g v⁆ = g ⁅f x, v⁆)
    (level_subgroup_of_matrix_and_polynomial : ∀ v, A (g v) = g (A v)) {a : K} (ha : A.HasEigenvalue a) : φ a = a := by
  have bracket_eq_zero_of_fixed : ∀ j (m : ℤ) x, ⁅b.h j, x⁆ = m • x → ⁅b.h j, f x⁆ = m • f x := fun j m x p => by
    rw [← Int.cast_smul_eq_zsmul K] at p ⊢; exact lie_bracket_matrix_intertwine _ (b.h' j).2 _ _ p
  have bracket_map_of_fixed_vector : ∀ j, f (b.h j) = b.h j := fun j => sub_eq_zero.1 (z _ (f1.forall.2 (
    have k : ∀ (m : ℤ) x, ⁅b.h j, x⁆ = m • x → ⁅f (b.h j) - b.h j, f x⁆ = 0 := fun m x p => by
      rw [sub_lie, ← map_ring_bifiltration_exp_mul_exp, bracket_eq_zero_of_fixed j m x p, p, map_zsmul, sub_self]
    gen b (by simp) (fun x y p q => ⟨by rw [map_add, lie_add, p, q, add_zero], by
      rw [map_ring_bifiltration_exp_mul_exp, leibniz_lie, p, q, zero_lie, lie_zero, add_zero]⟩) (fun c x p => by
        obtain ⟨d, e⟩ := f2 c x
        rw [e, lie_smul, p, smul_zero]) (fun i => k _ _ (b.lie_h_e i j)) fun i => k _ _ (b.lie_h_f i j))))
  obtain ⟨c, hc⟩ := ht b
  let E : K → Prop := fun ν => ∃ (v : M) (μ : κ → K), v ≠ 0 ∧ A v = a • v ∧ (∀ j, ⁅b.h j, v⁆ = μ j • v) ∧ ∑ j, c j * μ j = ν
  obtain ⟨finset_spec, e0⟩ : ∃ ν, E ν := by
    let C : LieSubmodule K L M := ⟨A.eigenspace a, fun {x v} m => End.mem_eigenspace_iff.2 (by
      rw [cm, End.mem_eigenspace_iff.1 m, lie_smul])⟩
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.2 ha
    have := b.isLieAbelian_cartan
    obtain ⟨χ, _⟩ := exists_nontrivial_weightSpace_of_isSolvable K H C
    obtain ⟨v, v0⟩ := exists_ne (0 : weightSpace C χ)
    exact ⟨_, v.1.1, fun i => χ (b.h' i), fun z => v0 (Subtype.ext (Subtype.ext z)), End.mem_eigenspace_iff.1 v.1.2,
      fun i => congrArg Subtype.val ((mem_weightSpace χ _).1 v.2 (b.h' i)), rfl⟩
  obtain ⟨m, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => ¬E (finset_spec + m)) (by simpa using e0)
    (by_contra fun z => Set.infinite_of_injective_forall_mem (f := fun m : ℕ => finset_spec + m) (fun i j u => by simpa using u)
      (fun m => by
        obtain ⟨v, μ, v0, -, p, q⟩ := not_not.1 fun u => z ⟨m, u⟩
        exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (q ▸ exists_ring_maps_with_nilpotent_images b c p), v0⟩)
      (toEnd K L M (∑ j, c j • b.h j)).finite_hasEigenvalue)
  obtain ⟨v, μ, v0, v1, v2, v3⟩ := not_not.1 p
  have k : ∀ i (x : L), (∀ j, ⁅b.h j, x⁆ = b.A i j • x) → ⁅x, v⁆ = 0 := fun i x r => by_contra fun n => q
    ⟨_, _, n, by rw [cm, v1, lie_smul], fun j => valuation_of_directional_difference ((r j).trans (Int.cast_smul_eq_zsmul K _ _).symm) (v2 j), by
      simp only [mul_add, Finset.sum_add_distrib, hc, v3, Nat.cast_succ, add_assoc]⟩
  obtain ⟨s, e⟩ := top b st cm (w := v + g v) (μ := μ) (fun i => by
    rw [lie_add, lift_compatibility_of_intertwining, k i _ (b.lie_h_e i), k i _ fun j => bracket_eq_zero_of_fixed j _ _ (b.lie_h_e i j), map_zero, add_zero]) fun i => by
      obtain ⟨N, u⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := b.sl2 i) ⟨v0, v2 i, k i _ (b.lie_h_e i)⟩
      rw [lie_add, lift_compatibility_of_intertwining, bracket_map_of_fixed_vector, v2, g2, u, map_natCast, smul_add]
  have e1 : A (g v) = φ a • g v := by rw [level_subgroup_of_matrix_and_polynomial, v1, g2]
  have e2 : (a - s) • v = (s - φ a) • g v := by
    rw [map_add, v1, e1] at e
    linear_combination (norm := module) -e
  have spe_100 : ((s - φ a) * (φ a - a)) • g v = 0 := by
    have := congrArg A e2
    rw [map_smul, map_smul, v1, e1, smul_comm, e2] at this
    linear_combination (norm := module) -this
  rcases mul_eq_zero.1 ((smul_eq_zero.1 spe_100).resolve_right ((map_ne_zero_iff g g1).2 v0)) with d | d
  · rw [d, zero_smul] at e2
    linear_combination -d - (smul_eq_zero.1 e2).resolve_right v0
  · exact sub_eq_zero.1 d
end

section
open Polynomial IntermediateField
variable {q : ℕ} [Fact q.Prime] {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}

theorem hom_agree_on_adjoin {S : Set ℂ} {x : ℂ} (m : x ∈ adjoin ℚ S) {φ ψ : ℂ →+* ℂ} (h : ∀ y ∈ S, φ y = ψ y) : φ x = ψ x :=
  (Subfield.closure_le (t := φ.eqLocusField ψ)).2 (Set.union_subset (Set.range_subset_iff.2 fun r =>
    (map_ratCast φ r).trans (map_ratCast ψ r).symm) h) m
theorem linear_dependence_of_minpoly_degree_bound {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, IsIntegral ℚ a) : ∃ θ ∈ adjoin ℚ S, IsIntegral ℚ θ ∧ S ⊆ ℚ⟮θ⟯ := by
  have := f.to_subtype
  have := finiteDimensional_adjoin h
  obtain ⟨θ, e⟩ := Field.exists_primitive_element ℚ (adjoin ℚ S)
  exact ⟨θ, θ.2, (Algebra.IsIntegral.isIntegral θ).map (adjoin ℚ S).val, fun x m => by
    rw [← lift_adjoin_simple, e, lift_top]; exact subset_adjoin ℚ S m⟩
theorem exists_alg_equiv_of_fixed_values {x y : ℂ} (h : IsIntegral ℚ x) (m : y ∈ (minpoly ℚ x).aroots ℂ) : ∃ τ : ℂ ≃+* ℂ, τ x = y := by
  have := adjoin.finiteDimensional h
  have : Countable ℚ⟮x⟯ := (Module.finBasis ℚ ℚ⟮x⟯).equivFun.injective.countable
  obtain ⟨τ, e⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 ℚ⟮x⟯.toSubfield this).1 ((algHomAdjoinIntegralEquiv ℚ h).symm ⟨y, m⟩).toRingHom
  exact ⟨τ, (e (AdjoinSimple.gen ℚ x)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen ℚ h _)⟩
theorem valuation_nat_eq_one_of_comap_eq (τ : ℂ ≃+* ℂ) {x : ℂ} (h : O.valuation (τ x) < 1) : (O.comap τ.toRingHom).valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h ⊢
  simpa [ValuationSubring.mem_comap] using h

variable (v : O.valuation (q : ℂ) < 1)
include v
theorem valuation_eq_one_iff_mem_and_inv {m : ℕ} (h : ¬ q ∣ m) : O.valuation (m : ℂ) = 1 := by
  obtain ⟨a, b, c⟩ := (Nat.prime_iff_prime_int.1 Fact.out).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd_natCast.1 h)
  have k : ∀ (a : ℤ) (x : ℂ), O.valuation x < 1 → O.valuation (a * x) < 1 := fun a x u => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt u
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O m)).eq_of_not_lt fun u => ?_
  have := O.valuation.map_add_lt (k a _ v) (k b _ u)
  rw [show (a : ℂ) * q + b * m = 1 by exact_mod_cast c, map_one] at this
  exact lt_irrefl _ this
theorem embedding_norm_bound_of_galois_bounds {d : ℂ} (d0 : d ≠ 0) (h : IsAlgebraic ℚ d) : ∀ᶠ t : ℕ in Filter.atTop, O.valuation (q : ℂ) ^ t ≤ O.valuation d := by
  obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h.inv).exists_integral_multiple
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := O))
  obtain ⟨t, m, a, b⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 n0) q (Fact.out : q.Prime).ne_one
  have c : O.valuation (n : ℂ) = O.valuation (q : ℂ) ^ t := by
    have : O.valuation (n.natAbs : ℂ) = O.valuation (n : ℂ) := by
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
    rw [← this, b, Nat.cast_mul, map_mul, valuation_eq_one_iff_mem_and_inv v a, mul_one, Nat.cast_pow, map_pow]
  refine Filter.eventually_atTop.2 ⟨t, fun t' l => (pow_le_pow_right_of_le_one' v.le l).trans ?_⟩
  rw [← c, show (n : ℂ) = w * d by rw [show (w : ℂ) = n • d⁻¹ from e, zsmul_eq_mul, inv_mul_cancel_right₀ d0], map_mul]
  exact mul_le_of_le_one_left' (O.valuation_le_one w)

variable (s : ∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1)
include s
theorem definable_coordinate_bounds {f : ℚ[X]} (m : f.Monic) {x : ℚ_[q]} (h : aeval x f = 0) : ∃ r ∈ f.aroots ℂ, σ r = r := by
  classical
  by_contra! n
  have al : ∀ r ∈ f.aroots ℂ, IsAlgebraic ℚ r := fun r a => ⟨f, m.ne_zero, (mem_aroots.1 a).2⟩
  obtain ⟨t, ht⟩ := ((Filter.eventually_all_finset (f.aroots ℂ).toFinset).2 fun r a => embedding_norm_bound_of_galois_bounds v
    (sub_ne_zero.2 (n r (Multiset.mem_toFinset.1 a))) (((al r (Multiset.mem_toFinset.1 a)).algHom
      σ.toRingHom.toRatAlgHom).sub (al r (Multiset.mem_toFinset.1 a)))).exists
  set d := (f.aroots ℂ).card
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  obtain ⟨u, hu⟩ := (Padic.denseRange_ratCast q).exists_mem_open (s := {z : ℚ_[q] | ‖aeval z f / q ^ (t * d + 1)‖ < 1})
    (isOpen_lt ((f.continuous_aeval.div_const _).norm) continuous_const) ⟨x, by simp [h]⟩
  have mixed_anticommutator_eq_scaled_delta : ‖((f.eval u / q ^ (t * d + 1) : ℚ) : ℚ_[q])‖ ≤ 1 := by
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℚ_[q]) u f
    simp only [eq_ratCast] at this
    push_cast
    exact this ▸ le_of_lt hu
  generalize hy : f.eval u / q ^ (t * d + 1) = y at mixed_anticommutator_eq_scaled_delta
  have y2 : O.valuation (y : ℂ) ≤ 1 := by
    rw [Rat.cast_def, map_div₀, valuation_eq_one_iff_mem_and_inv v (m := y.den) fun z => (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den y mixed_anticommutator_eq_scaled_delta)).not_lt
      (PadicInt.norm_natCast_lt_one_iff.2 z), div_one]
    exact (O.valuation_le_one_iff _).2 (intCast_mem O _)
  have h_le_4472 : ((f.aroots ℂ).map fun r : ℂ => (u - r) / q ^ t).prod = y * q := by
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) u f
    rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (m.map _)] at this
    simp only [eq_ratCast] at this
    rw [Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate, ← hy, this]
    push_cast
    rw [← pow_mul, pow_succ]
    field_simp
    rfl
  refine ((mul_le_of_le_one_left' y2).trans_lt v).not_ge ?_
  rw [← map_mul, ← h_le_4472, map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le fun _ a' => ?_
  obtain ⟨r, a, rfl⟩ := Multiset.mem_map.1 a'
  refine not_lt.1 fun z => ?_
  have := s ((u - r) / q ^ t) ((O.valuation_le_one_iff _).1 z.le) (((isAlgebraic_algebraMap u).sub (al r a)).mul
    ((isAlgebraic_natCast q).pow t).inv)
  rw [show σ ((u - r) / q ^ t) - (u - r) / q ^ t = -(σ r - r) / q ^ t by
    simp only [map_div₀, map_sub, map_ratCast, map_pow, map_natCast]; ring, map_div₀, Valuation.map_neg, map_pow,
    div_lt_one₀ (pow_pos (by simpa [pos_iff_ne_zero] using q0) t)] at this
  exact this.not_ge (ht r (Multiset.mem_toFinset.2 a))

theorem exists_column_choice_for_det_product (P : PadicComplexValuation q) {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, IsIntegral ℚ a) : ∃ τ φ : ℂ ≃+* ℂ,
    (∀ x, φ (P.j x) = P.j x) ∧ ∀ a ∈ S, φ a = τ.symm (σ (τ a)) := by
  obtain ⟨θ, -, i, e⟩ := linear_dependence_of_minpoly_degree_bound f h
  let F := P.j.fieldRange
  have : Algebra.IsAlgebraic F ℂ := ⟨P.alg⟩
  have : IsAlgClosure F ℂ := ⟨inferInstance, this⟩
  let m := (minpoly F θ).map (algebraMap F ℂ)
  obtain ⟨η, m1, i', e'⟩ := linear_dependence_of_minpoly_degree_bound (S := Set.range m.coeff) m.finite_range_coeff (Set.forall_mem_range.2
    (isIntegral_coeff_of_dvd _ m (minpoly.monic i) ((minpoly.monic (P.alg θ).isIntegral).map _) (by
      rw [IsScalarTower.algebraMap_eq ℚ F ℂ, ← Polynomial.map_map]
      exact Polynomial.map_dvd _ (minpoly.dvd_map_of_isScalarTower ℚ F θ))))
  obtain ⟨x, rfl⟩ : η ∈ F := (Subfield.closure_le (t := F)).2 (Set.union_subset (Set.range_subset_iff.2 fun r =>
    SubfieldClass.ratCast_mem F r) (Set.range_subset_iff.2 fun k => coeff_map (algebraMap F ℂ) k ▸ Subtype.mem _)) m1
  obtain ⟨r, a, c⟩ := definable_coordinate_bounds v s (minpoly.monic i') (x := x) (P.j.injective
    ((aeval_algHom_apply P.j.toRatAlgHom x _).symm.trans ((minpoly.aeval ℚ _).trans (map_zero _).symm)))
  obtain ⟨τ, rfl⟩ := exists_alg_equiv_of_fixed_values i' a
  let ψ := (τ.trans (σ.trans τ.symm)).toRingHom
  have k : m.map ψ = m := Polynomial.ext fun k => (coeff_map _ _).trans (hom_agree_on_adjoin (ψ := RingHom.id ℂ) (e' ⟨k, rfl⟩)
    fun y z => by obtain rfl := z; exact τ.symm_apply_eq.2 c)
  obtain ⟨φ, z⟩ := minpoly.exists_algEquiv_of_root' (x := ψ θ) (P.alg θ) (by
    rw [← eval_map_algebraMap]
    change m.eval _ = 0
    rw [← k, eval_map, eval₂_hom, eval_map_algebraMap, minpoly.aeval, map_zero])
  exact ⟨τ, φ.toRingEquiv, fun x => φ.commutes ⟨_, x, rfl⟩, fun a m => hom_agree_on_adjoin (φ := φ.toRingEquiv.toRingHom) (ψ := ψ) (e m)
    fun y u => by obtain rfl := u; exact z⟩

theorem exists_independent_descent (P : PadicComplexValuation q) {T : Set ℂ} {b : ℕ} (hs : ∀ a ∈ T, IsAlgebraic ℚ a ∧ mem_and_fixed_by_compatible_automorphisms b a) (rational_matrix_bound_of_similitude : ¬ q ∣ b) {ι : Type} [Finite ι]
    {t : ι → ℂ} (ht : ∀ i, t i ∈ Subfield.closure (Set.range P.j ∪ T)) {p : ℚ[X]} (p0 : p ≠ 0)
    (h : ∀ φ : ℂ ≃+* ℂ, (∀ x, φ (P.j x) = P.j x) → (∀ i, φ (t i) = t i) → ∀ a, aeval a p = 0 → φ a = a) {a : ℂ}
    (ha : aeval a p = 0) : σ a = a := by
  choose T' t1 t2 using fun i => exists_finset_of_mem_adjoin (F := ℚ) (S := Set.range P.j ∪ T)
    (Subfield.closure_mono Set.subset_union_right (ht i))
  obtain ⟨τ, φ, f1, f2⟩ := exists_column_choice_for_det_product v s P (S := p.rootSet ℂ ∪ (⋃ i, T' i) ∩ T) ((p.rootSet_finite ℂ).union
    ((Set.finite_iUnion fun i => (T' i).finite_toSet).inter_of_left T)) fun a m => IsAlgebraic.isIntegral
      (m.elim (fun m => ⟨p, p0, aeval_eq_zero_of_mem_rootSet m⟩) fun m => (hs a m.2).1)
  have k : aeval (τ.symm a) p = 0 := (aeval_algHom_apply τ.symm.toRingHom.toRatAlgHom a p).trans (by rw [ha, map_zero])
  have := (f2 _ (.inl ((mem_rootSet_of_ne p0).2 k))).symm.trans (h φ f1 (fun i => hom_agree_on_adjoin (φ := φ.toRingHom) (ψ := RingHom.id ℂ)
    (t2 i) fun y m => (t1 i m).elim (fun ⟨x, e⟩ => e ▸ f1 x) fun m' => (f2 y (.inr ⟨Set.mem_iUnion.2 ⟨i, m⟩, m'⟩)).trans
      ((hs y m').2 q (O.comap τ.toRingHom) (τ.trans (σ.trans τ.symm)) Fact.out rational_matrix_bound_of_similitude (valuation_nat_eq_one_of_comap_eq τ (by rwa [map_natCast]))
        fun c m al => valuation_nat_eq_one_of_comap_eq τ (by simpa using s (τ c) m (al.algHom τ.toRingHom.toRatAlgHom)))) _ k)
  simpa using this
end

open Matrix Complex finite_scale_index.L W ClosedProjectiveEmbedding
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : IntegralLieBracket n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_quartic_duplication_matrix {𝔰 𝔱 : WeightedIrreducibilityBounds n ℂ} (k : satisfies_spectral_condition L 𝔰) {e : Fin n → transform_compatible n ℂ} (o : CompleteOrthogonalIdempotents e) (t1 : 𝔱 ≤ 𝔰)
    (t2 : ∀ x ∈ 𝔰, com_120 L x 𝔱 → x ∈ 𝔱) (matrix_submodule_bound_combined : ∀ s ∈ 𝔱, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (X : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x1 : ∀ x ∈ 𝔰, ∀ y ∈ 𝔰, X (ad L ℂ x *ᵥ y) = X x * X y - X y * X x)
    (deformed_anticommutator : ∀ (τ : ℂ ≃+* ℂ) x, (X x).map τ = X (τ ∘ x)) (φ : ℂ ≃+* ℂ) (p1 : ∀ x ∈ 𝔰, φ ∘ x ∈ 𝔰 ∧ φ.symm ∘ x ∈ 𝔰)
    (p2 : ∀ χ, (e χ).map φ = e χ) {A : Matrix ι ι ℂ} (a1 : A ∈ Algebra.adjoin ℂ (X '' 𝔰)) (a2 : ∀ x ∈ 𝔰, A * X x = X x * A)
    (a3 : A.map φ.symm = A) {a : ℂ} (h : a ∈ spectrum ℂ A) : φ a = a := by
  have w := level_lattice_pair_of_spectral_condition k
  have := w.scaled_mul_mem_filtration
  have ex : ∀ x y : complex_coordinate_condition n ℂ, (∀ χ, e χ *ᵥ x = e χ *ᵥ y) → x = y := fun x y u => by
    rw [← one_mulVec x, ← one_mulVec y, ← o.complete, sum_mulVec, sum_mulVec]; exact Finset.sum_congr rfl fun χ _ => u χ
  choose! c dg using show ∀ s ∈ 𝔱, ∃ c : Fin n → ℂ, ∀ χ x, e χ *ᵥ ad L ℂ s *ᵥ x = c χ • e χ *ᵥ x from fun s m =>
    ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (matrix_submodule_bound_combined s m)).imp fun c u χ x => by
      rw [mulVec_mulVec, ← u, ← smul_mulVec, Finset.mul_sum]
      simp [o.mul_eq]
  have norm_bound_operator_action : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, ad L ℂ s *ᵥ t = 0 := fun s m t m' => w.2 _ (w.1 s (t1 m) t (t1 m')) fun y _ => by
    generalize ad L ℂ (ad L ℂ s *ᵥ t) *ᵥ y = z
    rw [ad_mul_vec_eq_commutator, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ex _ _ fun χ => by rw [dg s m, dg t m', dg t m', dg s m, smul_comm]
  have a' : ∀ t ∈ 𝔱, ∀ y, ad L ℂ t *ᵥ ad L ℂ t *ᵥ y = 0 → ad L ℂ y *ᵥ t = 0 := fun t m y u => by
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    refine ex _ _ fun χ => ?_
    have := congrArg (e χ *ᵥ ·) u
    simp only [dg t m, mulVec_zero, smul_eq_zero] at this ⊢
    tauto
  have lie_bracket_matrix_intertwine : ∀ t ∈ 𝔱, ∀ (d : ℂ) x, ad L ℂ t *ᵥ x = d • x → ad L ℂ t *ᵥ (φ ∘ x) = d • (φ ∘ x) := fun t m d x u => ex _ _ fun χ => by
    have := congrArg (e χ *ᵥ ·) u
    simp only [dg t m, mulVec_smul] at this ⊢
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this ⊢
    exact this.imp_right fun z => (congrArg (· *ᵥ _) (p2 χ)).symm.trans ((map_matrix_mul_vec_1 φ.toRingHom _ _).symm.trans
      (funext fun i => (congrArg φ (congrFun z i)).trans (map_zero φ)))
  let H := (exists_subst_hom_preserving_constant (L := L) (V := 𝔱) fun s m t m' => Set.mem_of_eq_of_mem (norm_bound_operator_action s m t m') 𝔱.zero_mem).comap (exists_subst_hom_preserving_constant w.1).incl
  have : H.IsCartanSubalgebra := is_cartan_of_double_bracket (fun x m y m' => Subtype.ext (norm_bound_operator_action _ m _ m')) fun y u => t2 _ y.2 fun t m =>
    a' t m _ (congrArg Subtype.val (u ⟨t, t1 m⟩ m))
  obtain ⟨κ, _, ⟨b⟩⟩ := is_transcendence_basis_sum_elim H
  let ρ : exists_subst_hom_preserving_constant w.1 →ₗ⁅ℂ⁆ Module.End ℂ (ι → ℂ) :=
    toLinAlgEquiv'.toAlgHom.toLieHom.comp ⟨X ∘ₗ 𝔰.subtype, fun {x y} => x1 _ x.2 _ y.2⟩
  let _ := LieRingModule.compLieHom (ι → ℂ) ρ
  have := LieModule.compLieHom (ι → ℂ) ρ
  refine (φ.symm_apply_eq.1 (exists_base_coordinates_of_galois_stable_line b (A := toLinAlgEquiv' A) (fun P => show ∀ v ∈ P, A *ᵥ v ∈ P from ?_)
    (fun x v => show A *ᵥ X x.1 *ᵥ v = X x.1 *ᵥ A *ᵥ v by rw [mulVec_mulVec, mulVec_mulVec, a2 _ x.2])
    (fun t u => Subtype.ext (w.2 _ t.2 fun y m => congrArg Subtype.val (u ⁅t, ⟨y, m⟩⁆))) φ.symm.toRingHom
    (.mk' (fun x => ⟨φ ∘ x.1, (p1 _ x.2).1⟩) fun x y => Subtype.ext (funext fun i => map_add φ _ _))
    (.mk' (φ.symm ∘ ·) fun x y => funext fun i => map_add φ.symm _ _)
    (fun x => ⟨⟨_, (p1 _ x.2).2⟩, Subtype.ext (funext fun i => φ.apply_symm_apply _)⟩)
    (fun c x => ⟨φ c, Subtype.ext (funext fun i => map_mul φ _ _)⟩) (fun x y => Subtype.ext (map_commutator_expansion_1 φ _ _))
    (fun t m d x u => Subtype.ext (lie_bracket_matrix_intertwine _ m d _ (congrArg Subtype.val u))) φ.symm.injective.comp_left
    (fun c v => funext fun i => map_mul φ.symm _ _) (fun x v => ((map_matrix_mul_vec_1 φ.symm.toRingHom (X (φ ∘ x.1)) v).trans
      (congrArg (· *ᵥ _) ((deformed_anticommutator φ.symm _).trans (congrArg X (funext fun i => φ.symm_apply_apply _))))).symm)
    (fun v => ((map_matrix_mul_vec_1 φ.symm.toRingHom A v).trans (congrArg (· *ᵥ _) a3)).symm)
    (Module.End.hasEigenvalue_iff_mem_spectrum.2 ((AlgEquiv.spectrum_eq (toLinAlgEquiv' (R := ℂ)) A).ge h)))).symm
  clear a2 a3 h
  induction a1 using Algebra.adjoin_induction with
  | mem B m => obtain ⟨x, m, rfl⟩ := m; exact fun v u => P.lie_mem (x := ⟨x, m⟩) u
  | algebraMap r => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact P.smul_mem r u
  | add B C _ _ p q => exact fun v u => add_mulVec B C v ▸ add_mem (p v u) (q v u)
  | mul B C _ _ p q => exact fun v u => mulVec_mulVec v B C ▸ p _ (q v u)

theorem sq_le_sum_coeff_mul_sum_norm {J R : Matrix ι ι ℂ} {c : ℂ} (j : J * J = -1) (c0 : c ≠ 0) (h : J * R - R * J = c • R) : R ^ 2 = 0 := by
  have e : c • (J * R + R * J) = J * J * R - R * (J * J) := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]; noncomm_ring
  rw [j, neg_one_mul, mul_neg_one, sub_self, smul_eq_zero_iff_right c0] at e
  have : (c + c) • (R * R) = (J * R + R * J) * R - R * (J * R + R * J) := by
    rw [add_smul]
    nth_rw 1 [← mul_smul_comm]
    rw [← smul_mul_assoc, ← h]; noncomm_ring
  rwa [e, zero_mul, mul_zero, sub_zero, smul_eq_zero_iff_right (mt add_self_eq_zero.1 c0), ← pow_two] at this

variable (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_lattice_map (τ : ℂ ≃+* ℂ) (x : complex_coordinate_condition n ℂ) : (matrix_lattice_of_coprime_level ρ ℂ x).map τ = matrix_lattice_of_coprime_level ρ ℂ (τ ∘ x) := by
  ext a b; simp [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem complex_extension_apply_rat (x : complex_coordinate_condition n ℚ) : matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = (Algebra.ofId ℚ ℂ).mapMatrix (ρ x) := by rw [complex_coordinates_of_rat, matrix_extension_rat_cast]; rfl
theorem representation_bracket_eq_commutator {V : RootCorootAxioms n} (h : ∀ x ∈ V, ∀ y ∈ V, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral V, ∀ y ∈ exists_uniform_bound_of_small_sq_integral V,
    matrix_lattice_of_coprime_level ρ ℂ (ad L ℂ x *ᵥ y) = matrix_lattice_of_coprime_level ρ ℂ x * matrix_lattice_of_coprime_level ρ ℂ y - matrix_lattice_of_coprime_level ρ ℂ y * matrix_lattice_of_coprime_level ρ ℂ x := fun x a y b => by
  induction a, b using Submodule.span_induction₂ with
  | mem_mem _ _ a b =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨y, b, rfl⟩ := b
    rw [← Lie.exists_integral_commutator_expansion, ← complexify_ad_mul_vec_1, real_ad_rat, complex_extension_apply_rat, complex_extension_apply_rat, complex_extension_apply_rat, h x a y b, map_sub, map_mul, map_mul]
  | zero_left => simp [ad_zero_2]
  | zero_right => simp
  | add_left _ _ _ _ _ _ p q => rw [ad_add_3, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | add_right _ _ _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
  | smul_left _ _ _ _ _ p => rw [ad_smul_of_comm_ring, smul_mulVec, map_smul, map_smul, p, smul_sub, smul_mul_assoc, mul_smul_comm]
  | smul_right _ _ _ _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, smul_mul_assoc, mul_smul_comm]

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem analytic_comparison_of_trace (t : D.ultrafilter_bounded U y) : Disjoint (D.exists_common_valuation_denominator U) U := Submodule.disjoint_def.2 fun z a b => by
  have := t.2 (U ⊓ (⊥ : RootCorootAxioms 1).comap (of fun _ => z ᵥ* scaled_mul_mem_filtration D.L ℚ).mulVecLin) (fun x p x' p' => ⟨t.1.2.1 x p.1 x' p'.1,
    funext fun _ => (dotProduct_mulVec z (scaled_mul_mem_filtration D.L ℚ) (ad D.L ℚ x *ᵥ x')).symm.trans (neg_eq_zero (a := (_ : ℚ)).1 (by
      rw [← ad_skew_adjoint, mem_matrix_centralizer_iff.1 a x p.1, zero_dotProduct]))⟩) fun p m => by
    rw [derivation_residue_inf]
    refine ⟨m.1, mem_residue_set_comap.2 (Set.mem_of_eq_of_mem (funext fun _ => ?_) (zero_mem _))⟩
    have : cartier_operator_of_perfect_field z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ p = 0 := by
      rw [← neg_neg p, ← ad_sq_eq_neg t.1.1 m.2, ← ad_mul_vec_eq_neg_swap, ← neg_eq_zero, ← ad_skew_adjoint,
        mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span a) _ (ad_mem_of_mem_derivation_residue t.1.2.2 p m.1), zero_dotProduct]
    rw [dotProduct_mulVec] at this
    simpa [exists_positive_trace_ratio, cartier_operator_of_perfect_field, mulVec, vecMul, dotProduct, scaled_mul_mem_filtration] using this
  exact funext fun j => Rat.cast_eq_zero.1 (congrFun (pairing_radical_eq_zero t.1 _ (rational_cast_mem_real_span b) (real_pairing_zero_of_rat_pairing_zero fun x m =>
    (dotProduct_mulVec _ _ _).trans (congrFun (this m).2 0))) j)

theorem isolate_weight_component (h : y ∈ D.X) {x : complex_coordinate_condition D.n ℂ} (p : D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.complex_structure_intertwine y *ᵥ x = s • x := by
  have a : D.complex_structure_intertwine y * D.complex_structure_intertwine y ^ 2 = -D.complex_structure_intertwine y := by
    have := congrArg ofRealHom.mapMatrix (connectedComponentIn_subset _ _ h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]; exact this
  have b : D.complex_structure_intertwine y * D.exi_101 y = I • D.exi_101 y ∧ D.complex_structure_intertwine y * D.pm y = -I • D.pm y := by
    simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, a, ← pow_two]
    constructor <;> match_scalars <;> first | ring1 | linear_combination I_mul_I / 2
  rcases p with p | p
  · exact ⟨I, I_ne_zero, by rw [← p, mulVec_mulVec, b.1, smul_mulVec]⟩
  · exact ⟨-I, neg_ne_zero.2 I_ne_zero, by rw [← p, mulVec_mulVec, b.2, smul_mulVec]⟩

theorem sq_le_sum_norm_pow_sq {g : ℕ} {ρ ρ' : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ} {τ} (r : Real D U ρ y τ) (e : ∀ x ∈ U, ρ' x = ρ x) {x} (m : x ∈ exists_uniform_bound_of_small_sq_integral U)
    (p : D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : matrix_lattice_of_coprime_level ρ' ℂ x ^ 2 = 0 := by
  obtain ⟨s, s0, u⟩ := isolate_weight_component r.1.1.1 p
  obtain ⟨f, f1, f2⟩ := r.2.2.2.2
  have map_ring_bifiltration_exp_mul_exp : ∀ z ∈ derivation_residue_set U, matrix_lattice_of_coprime_level ρ' ℂ (block_mem_lie_algebra_iff z) = ofRealAm.mapMatrix (f z) := fun z a => (complex_matrix_lattice_eq_map_real _ z).trans (congrArg (·.map ofReal)
    ((mul_vec_mem_of_generators (W := LinearMap.eqLocus (matrix_lattice_of_coprime_level ρ' ℝ) f)).2 (fun w b => (rational_lattice_map_cast _ w).trans (e w b ▸ (f1 w).symm)) a))
  let J := ofRealAm.mapMatrix (SiegelGeometry.complex_of_rooted_direction_system τ)
  refine sq_le_sum_coeff_mul_sum_norm (J := J) (by rw [← map_mul, ((SiegelGeometry.coefficient_norm_estimate g).1 τ r.2.1).1, map_neg, map_one]) (mul_ne_zero two_ne_zero s0) ?_
  rw [mul_smul, ← map_smul, ← u]
  refine linear_map_mem_of_span (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J) ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ)
    ((2 : ℂ) • matrix_lattice_of_coprime_level ρ' ℂ ∘ₗ (D.complex_structure_intertwine y).mulVecLin)) (fun w b => ?_) m
  change J * _ - _ * J = (2 : ℂ) • matrix_lattice_of_coprime_level ρ' ℂ (Lie.exists_integral_commutator_expansion D.L ℂ _ _)
  rw [← complexify_ad_mul_vec_1, map_ring_bifiltration_exp_mul_exp _ (rational_cast_mem_real_span b), map_ring_bifiltration_exp_mul_exp _ (r.1.1.2.2 w b), ← map_mul, ← map_mul, ← map_sub, f2 _ (rational_cast_mem_real_span b), two_smul, two_smul,
    map_add]

theorem trace_span_of_paired_scalars {C : D.LevelIndexedCoordinateFamily} {k} {l : ℕ} [Fact l.Prime] {P : PadicComplexValuation l} {φ : ℂ ≃+* ℂ} (h : ∀ x, φ (P.j x) = P.j x) {x}
    (m : x ∈ is_semisimple_ad_of_commuting C k y P) : φ ∘ x ∈ is_semisimple_ad_of_commuting C k y P := by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 m.2
  refine ⟨comp_aut_mem φ m.1, Submodule.mem_sup.2 ⟨φ ∘ a, ?_, _, comp_aut_mem φ q, funext fun i => (map_add φ _ _).symm⟩⟩
  clear m
  induction p using Submodule.span_induction with
  | mem z u =>
    obtain ⟨u, g, x, p, q, r, rfl⟩ := u
    exact Submodule.subset_span ⟨u, g, x, p, q, r, funext fun i => h _⟩
  | zero => exact Set.mem_of_eq_of_mem (funext fun i => map_zero φ) (zero_mem (lie_residual_commutes C k y P))
  | add _ _ _ _ p q => exact Set.mem_of_eq_of_mem (funext fun i => map_add φ _ _) (add_mem p q)
  | smul c _ _ p => exact Set.mem_of_eq_of_mem (funext fun i => map_mul φ _ _) (Submodule.smul_mem _ (φ c) p)

theorem number_field_condition_of_arithmetic_valuation (S : DerivationEmbeddingInvariance) : valuation_condition_of_tower_and_prime S := fun _ pl ge tr D U₀ sl => by
  obtain ⟨c, hc⟩ := tr D U₀ sl
  refine ⟨c, fun y hy k η i ho U 𝔢 g ρ τ d r => ?_⟩
  obtain ⟨p, b, T, pp, -, exi_122, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos exi_122, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, matrix_submodule_bound_combined⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, -, mul_106⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (analytic_comparison_of_trace d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := representation_bracket_eq_commutator (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, mem_matrix_centralizer_iff.1 (d.2.2.2.1 p') b q, ad_mul_vec_eq_neg_swap a b', mem_matrix_centralizer_iff.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : is_semisimple_ad_of_commuting (S.C D) k y P ≤ exists_uniform_bound_of_small_sq_integral (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : exists_uniform_bound_of_small_sq_integral U ≤ exists_uniform_bound_of_small_sq_integral (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine exists_independent_descent v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => exists_quartic_duplication_matrix shifted_commutator_sandwich_eq_zero e1 t1 t2
      (fun s m => matrix_submodule_bound_combined s (Submodule.mem_sup_left m)) (matrix_lattice_of_coprime_level ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (matrix_lattice_map ρ') φ
      (fun x m => ⟨trace_span_of_paired_scalars f1 m, trace_span_of_paired_scalars (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ' ℂ '' is_semisimple_ad_of_commuting (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (mul_106 _ (R.toLinearMap ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (matrix_lattice_of_coprime_level ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← matrix_lattice_map, ← RingEquiv.mapMatrix_apply, ← map_pow, sq_le_sum_norm_pow_sq r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (matrix_lattice_of_coprime_level ρ' ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, complex_extension_apply_rat] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (matrix_lattice_of_coprime_level ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show matrix_lattice_of_coprime_level ρ' ℂ w = 0 from linear_map_mem_of_span (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, complex_extension_apply_rat, r1 x m, map_zero]) q', add_zero]
  · refine linear_map_mem_of_span (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * matrix_lattice_of_coprime_level ρ' ℂ _ = matrix_lattice_of_coprime_level ρ' ℂ _ * _ from ?_) (sl p)
    rw [complex_extension_apply_rat, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]

end finite_scale_index.BinaryPolynomial_1.LevelFieldConditions
