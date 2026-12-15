import P.ArithmeticFunctionFamily_M32806
import P.ExistsResidueSpecialization_M40362

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.SubmoduleFiltration
open Set TensorProduct IntermediateField Cardinal MvPowerSeries
section exists_bounded_conjugate_fields
variable {k F K L M N E A σ ι : Type} [Field k] [Field F] [Field K] [Field L] [Field M] [Field N] [Field E] [Field A]
theorem exists_simultaneous_valuation_witness [Fintype ι] [Algebra F E] (j : E →+* M) (X : ι → M) (e : ι → E)
    (h : ∀ φ : E →ₗ[F] F, ∑ i, X i * j (algebraMap F E (φ (e i))) = 0) : ∑ i, X i * j (e i) = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace F E
  let s := Finset.univ.biUnion fun i => (b.repr (e i)).support
  have he : ∀ i, e i = ∑ l ∈ s, algebraMap F E (b.coord l (e i)) * b l := fun i => by
    refine (b.linearCombination_repr (e i)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (e i)).support) (Finset.mem_univ i)) (fun l (a : F) => a • b l) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun l _ => Algebra.smul_def _ _
  calc ∑ i, X i * j (e i) = ∑ i, ∑ l ∈ s, X i * j (algebraMap F E (b.coord l (e i))) * j (b l) := Finset.sum_congr rfl fun i _ => by
        refine (congrArg (fun a => X i * j a) (he i)).trans ?_
        simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, h, zero_mul]
theorem vojta_tower_bounds (A N M : Type) [Field A] [Field N] [Field M] [Algebra A N] [Algebra N M] [Algebra A M] [IsScalarTower A N M] : Algebra.trdeg A N + Algebra.trdeg N M = Algebra.trdeg A M := trdeg_add_eq A N
theorem lie_102 [Algebra A N] [Algebra N M] [Algebra A M] [IsScalarTower A N M] {v : ι → M} (wed_100 : AlgebraicIndependent A v) (ha : ∀ i, IsAlgebraic N (v i)) : #ι ≤ Algebra.trdeg A N := by
  let v' : ι → algebraicClosure N M := fun i => ⟨v i, mem_algebraicClosure_iff.2 (ha i)⟩
  have h1 : AlgebraicIndependent A v' := .of_comp ((algebraicClosure N M).val.restrictScalars A) wed_100
  have h2 := vojta_tower_bounds A N (algebraicClosure N M)
  rw [trdeg_eq_zero (R := N), add_zero] at h2
  exact h1.cardinalMk_le_trdeg.trans_eq h2.symm
theorem algebraic_independent_of_adjoin_eq_top [Algebra A L] [Finite σ] (S : Set L) (v : σ → L) (h : ∀ s ∈ S, IsAlgebraic (adjoin A (range v)) s) (hd : #σ ≤ Algebra.trdeg A (adjoin A S)) : AlgebraicIndependent A v := by
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' A (adjoin A S)
  have le : adjoin A S ≤ (algebraicClosure (adjoin A (range v)) L).restrictScalars A := adjoin_le_iff.2 fun s hs => mem_algebraicClosure_iff.2 (h s hs)
  have h1 := lie_102 (N := adjoin A (range v)) (hw.1.map' (f := (adjoin A S).val) Subtype.val_injective) fun i => mem_algebraicClosure_iff.1 (le (w i).2)
  let v' : σ → adjoin A (range v) := fun i => ⟨v i, subset_adjoin A _ ⟨i, rfl⟩⟩
  have top : adjoin A (range v') = ⊤ := IntermediateField.lift_injective (adjoin A (range v)) (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]; rfl)
  have _i := GeneratedSubfields.uniform_matrix_estimate_of_arithmetic (Algebra.adjoin A (range v')) top fun x hx => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin A (range v'))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite A v' ((hd.trans_eq hw.cardinalMk_eq_trdeg.symm).trans h1)).1.map' (f := (adjoin A (range v)).val) Subtype.val_injective
theorem geometric_reduction_of_scalar_tower [CharZero F] [Finite σ] [Fintype ι] [Algebra F K] [Algebra A E] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [Algebra.IsAlgebraic A E] [Algebra F E] [Algebra F L] [IsScalarTower F E L]
    (hg : GeometricReductionHypotheses F K) (j : K →ₐ[F] L) {z : σ → K} (hz : IsTranscendenceBasis F z) (hd : #σ ≤ Algebra.trdeg A (adjoin A (range j))) (g : ι → K) (e : ι → E)
    (h : ∑ i, j (g i) * algebraMap E L (e i) = 0) (φ : E →ₗ[F] F) : ∑ i, g i * algebraMap F K (φ (e i)) = 0 := by
  have le : ∀ a ∈ Algebra.adjoin F (range z), j a ∈ algebraicClosure (adjoin A (range (j ∘ z))) L := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin A _ ⟨i, rfl⟩⟩ : adjoin A (range (j ∘ z))))
    | algebraMap c =>
      rw [j.commutes, IsScalarTower.algebraMap_apply F E L]
      exact mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := A) (algebraMap F E c)).algebraMap (A := L)).tower_top _)
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have definable_formula_forall_of_reindex : AlgebraicIndependent A (j ∘ z) := algebraic_independent_of_adjoin_eq_top (range j) _ (forall_mem_range.2 fun a =>
    (IsAlgebraic.ringHom_of_comp_eq (S := algebraicClosure (adjoin A (range (j ∘ z))) L) ((j.toRingHom.comp (Algebra.adjoin F (range z)).val.toRingHom).codRestrict _ fun a => le a.1 a.2)
      j.toRingHom (hz.isAlgebraic.isAlgebraic a) (fun _ _ e => Subtype.ext (j.injective (congrArg Subtype.val e))) rfl).restrictScalars _) hd
  have h0 : (∑ i, e i ⊗ₜ[F] g i : E ⊗[F] K) = 0 := (injective_iff_map_eq_zero _).1 (GeneratedSubfields.cocharacter_injective hg j hz (definable_formula_forall_of_reindex.extendScalars E)) _ (by
    rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun i _ => (GeneratedSubfields.scalar_extension_tmul j _ _).trans (mul_comm _ _))
  have h1 := congrArg (fun x => TensorProduct.lid F K (φ.rTensor K x)) h0
  simp only [map_sum, map_zero, LinearMap.rTensor_tmul, lid_tmul, Algebra.smul_def] at h1
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1
abbrev definable_coordinate_bounds [Algebra k K] [Algebra k L] (x x' : K →ₐ[k] L) : Cardinal := Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x'))
theorem symplectic_similitude_product_transport [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra k A] [Algebra A E] [Algebra k E] [IsScalarTower k A E] [Algebra.IsAlgebraic A E] [Algebra F E] [IsScalarTower k F E]
    [Algebra k L] (ε : K ≃ₐ[k] A) {n d : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis k t) (hd : Algebra.trdeg F K = d) (x : K →ₐ[k] L) (f : F →ₐ[k] L)
    (H : ∀ (M : Type) [Field M] [Algebra k M] (j : E →ₐ[k] M) (i : L →ₐ[k] M) (y : K →ₐ[k] M), (∀ c, j (algebraMap F E c) = i (f c)) → (∀ a, y a = j (algebraMap A E (ε a))) → definable_coordinate_bounds y (i.comp x) ≤ d)
    (c : F) : IsAlgebraic x.fieldRange (f c) := by
  by_contra hc
  have first_factor_relation_of_product : Algebra.trdeg k K = n := ht.cardinalMk_eq_trdeg.symm.trans (mk_fin n)
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' F E
  have e1 := vojta_tower_bounds k A E
  rw [trdeg_eq_zero (R := A), add_zero, ← ε.trdeg_eq, first_factor_relation_of_product] at e1
  have e2 := vojta_tower_bounds k F E
  have spe_100 := vojta_tower_bounds k F K
  rw [← e1, ← hw.cardinalMk_eq_trdeg] at e2
  rw [hd, first_factor_relation_of_product] at spe_100
  obtain ⟨p, hp⟩ := lt_aleph0.1 (((self_le_add_right _ _).trans_eq e2).trans_lt (natCast_lt_aleph0))
  obtain ⟨q, hq⟩ := lt_aleph0.1 (((self_le_add_left _ _).trans_eq e2).trans_lt (natCast_lt_aleph0))
  have _i : Finite κ := lt_aleph0_iff_finite.1 (hq ▸ natCast_lt_aleph0)
  rw [hp] at e2 spe_100
  rw [hq] at e2
  let _i : Algebra F L := f.toRingHom.toAlgebra
  obtain ⟨M, _, _, _, _, j, top, tr⟩ := GeneratedSubfields.exists_extension_of_transcendence_basis hw L
  let _i : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have _i : IsScalarTower k L M := .of_algebraMap_eq fun _ => rfl
  have _i : IsScalarTower k F M := .of_algebraMap_eq fun a => (congrArg (algebraMap L M) (f.commutes a).symm).trans (IsScalarTower.algebraMap_apply F L M _).symm
  have h1 : AlgebraicIndependent k (x ∘ t) := ht.1.map' x.injective
  have le : Algebra.adjoin k (range (x ∘ t)) ≤ x.fieldRange.toSubalgebra := Algebra.adjoin_le (range_subset_iff.2 fun i => ⟨t i, rfl⟩)
  have h2 := (h1.option_iff_transcendental (f c)).2 fun h => hc (IsAlgebraic.ringHom_of_comp_eq (S := x.fieldRange) (Subalgebra.inclusion le).toRingHom (RingHom.id L) h (Subalgebra.inclusion_injective le) rfl)
  have h3 := h2.sumElim_comp (GeneratedSubfields.theta_congruence_of_odd_level j hw top tr)
  let y : K →ₐ[k] M := (j.restrictScalars k).comp ((IsScalarTower.toAlgHom k A E).comp ε.toAlgHom)
  have automorphy_factor_pow_ne_zero_and_continuous : ∀ c, j (algebraMap F E c) = algebraMap L M (f c) := fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply F L M c)
  have h4 := H M (j.restrictScalars k) (IsScalarTower.toAlgHom k L M) y automorphy_factor_pow_ne_zero_and_continuous fun _ => rfl
  have h5 : ∀ e, IsAlgebraic (adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))) (j e) := fun e =>
    (IsAlgebraic.ringHom_of_comp_eq (S := y.fieldRange) ((j.toRingHom.comp (algebraMap A E)).codRestrict y.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨ε.symm a, congrArg (fun a => j (algebraMap A E a)) (ε.apply_symm_apply a)⟩)
      j.toRingHom (Algebra.IsAlgebraic.isAlgebraic (R := A) e) (RingHom.injective _) rfl).tower_top _
  have _i : IsScalarTower k (adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))) M := .of_algebraMap_eq fun _ => rfl
  have abv_100 := lie_102 (N := adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))) h3 (by
    rintro (i | _ | i)
    · exact h5 _
    · exact (congrArg (IsAlgebraic _) (automorphy_factor_pow_ne_zero_and_continuous c)).mp (h5 _)
    · exact isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨t i, rfl⟩⟩ : adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))))
  rw [← vojta_tower_bounds k y.fieldRange, ← y.equivFieldRange.trdeg_eq, first_factor_relation_of_product, mk_sum, lift_id, lift_id, hq, mk_option, mk_fin] at abv_100
  have h7 := abv_100.trans (add_le_add le_rfl h4)
  norm_cast at h7 e2 spe_100
  omega
theorem exists_fiber_sum_ge_div (P : ℕ → Cardinal.{0} → Prop) (n : ℕ) (h0 : ∃ c, P 0 c) (hb : ∀ i ≤ n, ∀ c, P i c → c < n) : ∃ (i d : ℕ), d < n ∧ P i d ∧ ∀ c, P (i + 1) c → c ≤ d := by
  by_contra h
  have : ∀ i ≤ n, ∃ c, P i c ∧ (i : Cardinal) ≤ c := fun i => by
    induction i with
    | zero => exact fun _ => h0.imp fun c hc => ⟨hc, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, p, l⟩ := ih (by omega)
      have l' := hb i (by omega) c p
      obtain ⟨d, rfl⟩ := lt_aleph0.1 (l'.trans natCast_lt_aleph0)
      by_contra h'
      refine h ⟨i, d, by exact_mod_cast l', p, fun c pc => ?_⟩
      obtain ⟨d', rfl⟩ := lt_aleph0.1 ((hb _ hi c pc).trans natCast_lt_aleph0)
      have : ¬ i + 1 ≤ d' := fun a => h' ⟨d', pc, by exact_mod_cast a⟩
      norm_cast at l ⊢
      omega
  obtain ⟨c, p, l⟩ := this n le_rfl
  exact (hb n le_rfl c p).not_ge l
end exists_bounded_conjugate_fields
section exists_glued_residue_data
variable {k F K L σ σ' ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
def W (τ : K →ₐ[k] MvPowerSeries σ K) (m : ℕ) (u c : ι → K) : Prop := ∀ β : σ →₀ ℕ, β.degree < m → ∑ i, coeff β (τ (u i)) * c i = 0
def R (τ : K →ₐ[k] MvPowerSeries σ K) (U : Submodule k K) (a : ℕ) (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L) : Prop :=
  ∀ j > 0, ∀ (m : ℕ) (u c : Fin m → K), range u ⊆ (U ^ j :) → W τ (a * j) u c → ∑ i, x' (u i) * x (c i) = 0
variable (exists_computable_phase_bound : subfield_ideal_condition) {t : σ → K} {D : σ → Derivation k K K} {τ : K →ₐ[k] MvPowerSeries σ K} (T : DifferentialTaylorMap t D τ) {U : Submodule k K} {a b m : ℕ} {x x' x'' : K →ₐ[k] L}
omit [CharZero k] [Fintype σ] [DecidableEq σ] in
theorem R.mono (h : R τ U a L x x') (l : a ≤ b) : R τ U b L x x' := fun j p m u c q w => h j p m u c q fun β s => w β (s.trans_le (Nat.mul_le_mul_right j l))
include T
omit [Fintype σ] in
theorem sum_mul_coeff_eq_zero (u : ι → K) (h : ∀ c, W τ m c u → ∑ i, x' (u i) * x (c i) = 0) (n : ℕ) : ∀ α : σ →₀ ℕ, α.degree = n → ∀ c, W τ (m + n) c u → ∑ i, x' (u i) * x (coeff α (τ (c i))) = 0 := by
  induction n with
  | zero =>
    intro α e c w
    obtain rfl := (Finsupp.degree_eq_zero_iff α).1 e
    simp only [coeff_zero_eq_constantCoeff_apply, T.const]
    exact h c w
  | succ n ih =>
    intro α e c w
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 (show α ≠ 0 from fun h => by simp [h] at e)
    obtain ⟨α, rfl⟩ : ∃ α', α = α' + Finsupp.single l 1 := ⟨α - Finsupp.single l 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hl))).symm⟩
    have dg : ∀ β : σ →₀ ℕ, (β + Finsupp.single l 1).degree = β.degree + 1 := fun β => by rw [map_add, Finsupp.degree_single]
    have h1 := ih α (by have := dg α; omega) (fun i => D l (c i)) fun β s => by
      simp only [T.aev_100, mul_assoc, ← Finset.mul_sum]
      rw [w _ (by have := dg β; omega), mul_zero]
    have _i := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
    simp only [T.aev_100, map_mul, mul_left_comm _ (x ((α l : K) + 1)), ← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left ((map_ne_zero x).2 (Nat.cast_add_one_ne_zero _))
include exists_computable_phase_bound
theorem W.symm {u c : ι → K} (h : W τ m u c) : W τ m c u :=
  exists_computable_phase_bound k K K K σ σ ι t D τ t D τ (AlgHom.id k K) (AlgHom.id k K) c u m T T fun α s => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h α s)
theorem order_ge_iff_vanishing_condition [Algebra k F] [Algebra F K] [IsScalarTower k F K] {t' : σ' → F} {D' : σ' → Derivation k F F} {τ' : F →ₐ[k] MvPowerSeries σ' F} (T' : DifferentialTaylorMap t' D' τ') (u : ι → K) (c : ι → F) :
    (m : ℕ∞) ≤ (valuation_bound_of_derivation_stability τ' u c).order ↔ W τ m u fun i => algebraMap F K (c i) := by
  have cs : ∀ α, coeff α (valuation_bound_of_derivation_stability τ' u c) = ∑ i, u i * algebraMap F K (coeff α (τ' (c i))) := fun α => by simp only [valuation_bound_of_derivation_stability, map_sum, coeff_C_mul, coeff_map]
  refine ⟨fun h => exists_computable_phase_bound k K K F σ σ' ι t D τ t' D' τ' (AlgHom.id k K) (IsScalarTower.toAlgHom k F K) u c m T T' fun α s => (cs α).symm.trans (coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast s) h)),
    fun h => nat_le_order fun α s => (cs α).trans ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      (exists_computable_phase_bound k K F K σ' σ ι t' D' τ' t D τ (IsScalarTower.toAlgHom k F K) (AlgHom.id k K) c u m T' T (fun β s => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h β s)) α s))⟩
theorem R.exists_glued_residue_data (h : R τ U a L x x') {j : ℕ} (p : 0 < j) {u c : Fin m → K} (q : range u ⊆ (U ^ j :)) (w : W τ (2 * a * j) u c) (β : σ →₀ ℕ) (s : β.degree < a * j) :
    ∑ i, x' (coeff β (τ (u i))) * x (c i) = 0 :=
  exists_computable_phase_bound k L K K σ σ _ t D τ t D τ x' x u c (a * j) T T (fun α s => sum_mul_coeff_eq_zero T u (fun c w => h j p m u c q (w.symm exists_computable_phase_bound T)) _ α rfl c fun β s' => w.symm exists_computable_phase_bound T β (by rw [mul_assoc]; omega)) β s
theorem R.trans (h : R τ U a L x x') (h' : R τ U a L x' x'') : R τ U (2 * a) L x x'' := fun j p m u c q w => by
  let _i : Algebra K L := x'.toRingHom.toAlgebra
  refine exists_simultaneous_valuation_witness (F := K) (RingHom.id L) (fun i => x'' (u i)) (fun i => x (c i)) fun φ => h' j p m u _ q fun β s => ?_
  have := congrArg φ (h.exists_glued_residue_data exists_computable_phase_bound T p q w β s)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => (φ.map_smul _ _).symm).trans this
end exists_glued_residue_data
theorem intermediate_field_transfer_1 (exists_computable_phase_bound : subfield_ideal_condition) {k F K L A E σ' : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field A] [Field E] [Algebra k K] [Algebra k L] [Fintype σ'] [DecidableEq σ'] {n d a b : ℕ}
    {t : Fin n → K} {D : Fin n → Derivation k K K} {τ : K →ₐ[k] MvPowerSeries (Fin n) K} (T : DifferentialTaylorMap t D τ) {U : Submodule k K} {x x' : K →ₐ[k] L}
    [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra k A] [Algebra A E] [Algebra k E] [IsScalarTower k A E] [Algebra.IsAlgebraic A E] [Algebra F E] [IsScalarTower k F E]
    [Algebra E L] [Algebra A L] [IsScalarTower A E L] [Algebra F L] [IsScalarTower F E L] (ε : K ≃ₐ[k] A) (hε : ∀ a, x a = algebraMap E L (algebraMap A E (ε a))) (j' : K →ₐ[F] L) (hj : ∀ a, x' a = j' a)
    (pol_113 : GeometricReductionHypotheses F K) (pri_104 : Algebra.trdeg F K = d) (hd : d ≤ Algebra.trdeg A (adjoin A (range j'))) (r : R τ U b L x x') (norm_bound_operator_action : a ≤ b)
    (homogeneous_relation_matrix : ∀ (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L), R τ U (2 * b) L x x' → definable_coordinate_bounds x x' ≤ d)
    {t' : σ' → F} {D' : σ' → Derivation k F F} {τ' : F →ₐ[k] MvPowerSeries σ' F} (T' : DifferentialTaylorMap t' D' τ') : submodule_power_condition τ' U a := by
  intro L' _ _ y f H
  have _i := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' F K
  have mul_ad_eq_zero_of_weights := hz.cardinalMk_eq_trdeg.trans pri_104
  have _i : Finite κ := lt_aleph0_iff_finite.1 (mul_ad_eq_zero_of_weights ▸ natCast_lt_aleph0)
  refine symplectic_similitude_product_transport (E := E) ε T.tb pri_104 y f fun M _ _ j i' x₁ automorphy_factor_pow_ne_zero_and_continuous hx => homogeneous_relation_matrix M _ _ fun l p m u c q w => ?_
  simp only [hx]
  refine exists_simultaneous_valuation_witness (F := F) j.toRingHom (fun i => i' (y (u i))) (fun i => algebraMap A E (ε (c i))) fun φ => ?_
  have h1 := H l p m u (fun i => φ (algebraMap A E (ε (c i)))) q ((order_ge_iff_vanishing_condition exists_computable_phase_bound T T' _ _).2 fun β s =>
    geometric_reduction_of_scalar_tower (A := A) pol_113 j' hz (mul_ad_eq_zero_of_weights.trans_le hd) (fun i => coeff β (τ (u i))) (fun i => algebraMap A E (ε (c i))) (by
      simpa only [hε, hj] using r.exists_glued_residue_data exists_computable_phase_bound T p q w β (s.trans_le (Nat.mul_le_mul_right l norm_bound_operator_action))) φ)
  have h2 := congrArg i' h1
  simp only [map_sum, map_mul, map_zero, ← automorphy_factor_pow_ne_zero_and_continuous] at h2
  exact h2
theorem field_tower_derivation_property_of_uniformity (exists_computable_phase_bound : UniformBounds_1.subfield_ideal_condition) (fib : UniformBounds_1.analytic_continuation_hypothesis_1) : UniformBounds_1.power_series_subspace_bound_transfer := by
  intro k K _ _ _ _ hg n t D τ U T _ a ha ⟨s, ⟨m, u, c, hu, e⟩, s0, subgroup_image_eq_orbit⟩
  subst e
  have first_factor_relation_of_product : Algebra.trdeg k K = n := T.tb.cardinalMk_eq_trdeg.symm.trans (mk_fin n)
  have lt : ∀ (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L), R τ U (2 ^ n * a) L x x' → definable_coordinate_bounds x x' < n := fun L _ _ x x' r => by
    refine lt_of_not_ge fun l => s0 (order_eq_top_iff.1 (ENat.eq_top_iff_forall_ge.2 fun N => (order_ge_iff_vanishing_condition exists_computable_phase_bound T T u c).2 fun β _ => x.injective ?_))
    have h := r 1 one_pos m u c (by rwa [pow_one]) (by rw [mul_one]; exact (order_ge_iff_vanishing_condition exists_computable_phase_bound T T u c).1 subgroup_image_eq_orbit)
    have h1 := geometric_reduction_of_scalar_tower (A := x.fieldRange) (E := x.fieldRange) hg x' T.tb ((mk_fin n).trans_le l) u (fun i => ⟨x (c i), c i, rfl⟩) h
    have h2 := exists_simultaneous_valuation_witness (F := k) (algebraMap x.fieldRange L) (fun i => x (coeff β (τ (u i)))) (fun i => ⟨x (c i), c i, rfl⟩) fun φ => by
      have := congrArg (fun a => x (coeff β (τ a))) (h1 φ)
      simp only [map_sum, map_mul, map_zero, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_mul_C] at this
      exact this
    exact ((map_sum x _ _).trans ((Finset.sum_congr rfl fun i _ => map_mul x _ _).trans h2)).trans (map_zero x).symm
  obtain ⟨i, d, exi_145, ⟨L, _, _, x, x', r, pow_100⟩, homogeneous_relation_matrix⟩ := exists_fiber_sum_ge_div (fun i c => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (x x' : K →ₐ[k] L), R τ U (2 ^ i * a) L x x' ∧ definable_coordinate_bounds x x' = c) n
    ⟨_, K, inferInstance, inferInstance, AlgHom.id k K, AlgHom.id k K, fun j p m u c _ w => by
      simpa only [coeff_zero_eq_constantCoeff_apply, T.const, AlgHom.id_apply] using w 0 (by rw [map_zero]; positivity), rfl⟩
    (by rintro i l _ ⟨L, _, _, x, x', r, rfl⟩; exact lt L x x' (r.mono (Nat.mul_le_mul_right a (Nat.pow_le_pow_right two_pos l))))
  have h_loc_10280 : ∀ (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L), R τ U (2 * (2 ^ i * a)) L x x' → definable_coordinate_bounds x x' ≤ d := fun L _ _ x x' r =>
    homogeneous_relation_matrix _ ⟨L, _, _, x, x', r.mono (by rw [pow_succ', mul_assoc]), rfl⟩
  obtain ⟨F, pol_113, pri_104, estimate_of_bounded_index⟩ := fib k K T.fg (R τ U (2 ^ i * a)) (R τ U (2 * (2 ^ i * a))) d (fun L L' _ _ _ _ α x x' => by
    simp only [R, AlgHom.comp_apply, ← map_mul, ← map_sum, _root_.map_eq_zero]) (fun L _ _ x x' => ⟨fun x'' p q => p.trans exists_computable_phase_bound T q, h_loc_10280 L x x'⟩) L x x' r pow_100
  refine ⟨F, fun e => ?_, pol_113, fun q t' D' τ' T' => ⟨?_, fun b cp j p s ⟨m, u, c, hu, e⟩ s0 => ?_⟩⟩
  · subst e
    have spe_100 := vojta_tower_bounds k (⊥ : IntermediateField k K) K
    rw [(botEquiv k K).trdeg_eq, trdeg_eq_zero (R := k) (A := k), zero_add, pri_104, first_factor_relation_of_product] at spe_100
    exact exi_145.ne (by exact_mod_cast spe_100)
  · let E := algebraicClosure x.fieldRange L
    let _i : Algebra F L := (x'.toRingHom.comp (algebraMap F K)).toAlgebra
    let _i : Algebra F E := ((algebraMap F L).codRestrict E fun a => mem_algebraicClosure_iff.2 (estimate_of_bounded_index a.1 a.2)).toAlgebra
    have _i : IsScalarTower F E L := .of_algebraMap_eq fun _ => rfl
    have _i : IsScalarTower k F E := .of_algebraMap_eq fun a => Subtype.ext (x'.commutes a).symm
    exact intermediate_field_transfer_1 exists_computable_phase_bound T (E := E) (F := F) x.equivFieldRange (fun _ => rfl) ⟨x'.toRingHom, fun _ => rfl⟩ (fun _ => rfl) pol_113 pri_104 pow_100.ge r (Nat.le_mul_of_pos_left a (by positivity)) h_loc_10280 T'
  · subst e
    have sum_range_double_even_odd : (valuation_bound_of_derivation_stability τ' u c).order = (valuation_bound_of_derivation_stability τ u fun i => algebraMap F K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (order_ge_iff_vanishing_condition exists_computable_phase_bound T T' u c).trans (order_ge_iff_vanishing_condition exists_computable_phase_bound T T u _).symm
    exact sum_range_double_even_odd ▸ cp j p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (sum_range_double_even_odd.trans (order_eq_top_iff.2 h)))
end UniformBounds_1.SubmoduleFiltration
