import P.AlgebraicRelationOfCofiniteSpecializat_M74626
import P.AevalPreservesCongruence_M98524
import P.ExistsBoundedAnnihilatorOfAeval_M37478

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
open Subring exists_large_orbit_image_subset Function TensorProduct
variable {A B Q R S T F ι : Type} [CommRing A] [CommRing B] [CommRing Q] [CommRing R] [CommRing S] [CommRing T] [Field F]

theorem exists_ring_model_of_galois_rat_func [Finite ι] (χ : ι → Q →+* ℂ) (z : Q →+* ℂ) (h : ∀ q, ∃ c, z q = χ c q) : ∃ c, ∀ q, z q = χ c q := by
  have := Fintype.ofFinite ι
  obtain ⟨c, -, k⟩ := Submodule.exists_finiteIndex_of_cover (s := Finset.univ)
    (p := fun c => (z.eqLocus (χ c)).toAddSubgroup.toIntSubmodule) (Set.eq_univ_of_forall fun q => by simpa using h q)
  refine ⟨c, fun q => mul_left_cancel₀ (Nat.cast_ne_zero.2 k.1) ?_⟩
  have e : z _ = χ c _ := AddSubgroup.nsmul_index_mem (z.eqLocus (χ c)).toAddSubgroup q
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at e; exact e
theorem exists_binomial_sum_coefficients {φ : S →+* R} (h : φ.Etale) {β : R →+* A} {δ : R → A} (d : residue_derivation_compatible β δ) (z : ∀ s, δ (φ s) = 0) (r : R) : δ r = 0 := by
  obtain ⟨ψ, e⟩ := d.hom
  letI := φ.toAlgebra
  letI := (ψ.comp φ).toAlgebra
  haveI : Algebra.Etale S R := h
  have := Algebra.FormallyUnramified.ext' (R := S) (TrivSqZeroExt.fstHom A A A).toRingHom ⟨2, TrivSqZeroExt.kerIdeal_sq A A⟩
    ⟨ψ, fun _ => rfl⟩ ⟨(TrivSqZeroExt.inlHom A A).comp β, fun s => TrivSqZeroExt.ext (e _).1.symm ((e _).2.trans (z s)).symm⟩ fun x => (e x).1
  exact (e r).2.symm.trans (congrArg (fun f => (f r).snd) this)
def exists_bounded_integer_kernel_generators {β : R →+* A} {δ : R → A} (d : residue_derivation_compatible β δ) : Subring R where
  carrier := {r | δ r = 0}
  mul_mem' := fun {a b} (u : _ = _) (w : _ = _) => (d.2 a b).trans (by simp [u, w])
  one_mem' := d.tendsto_of_flat_valuation_transfer
  add_mem' := fun {a b} (u : _ = _) (w : _ = _) => (d.1 a b).trans (by simp [u, w])
  zero_mem' := d.exists_bounded_local_ideal_expansion
  neg_mem' := fun {a} (u : _ = _) => by simpa [u, d.exists_bounded_local_ideal_expansion] using (d.1 a (-a)).symm
theorem residue_derivation_comp {β : R →+* A} {δ : R → A} (d : residue_derivation_compatible β δ) (φ : S →+* R) : residue_derivation_compatible (β.comp φ) (δ ∘ φ) :=
  ⟨fun a b => (congrArg δ (map_add φ a b)).trans (d.1 _ _), fun a b => (congrArg δ (map_mul φ a b)).trans (d.2 _ _)⟩
theorem derivation_eq_zero_of_algebraic_int [CharZero F] {β : F →+* A} {δ : F → A} (d : residue_derivation_compatible β δ) {a : F} (h : IsAlgebraic ℤ a) : δ a = 0 := by
  obtain ⟨P, p0, p1⟩ := analytic_bound_of_small_range h
  have e := d.polynomial_intertwine_of_linear (A := ℤ) (fun z => intCast_mem (exists_bounded_integer_kernel_generators d) z) a P
  rw [p0, d.exists_bounded_local_ideal_expansion] at e
  exact ((IsUnit.mk0 _ p1).map β).mul_right_eq_zero.1 e.symm
theorem residue_derivation_compatible_id (d : Derivation ℤ R R) : residue_derivation_compatible (.id R) d := ⟨map_add d, fun a b => by simp [mul_comm]⟩
theorem algebraic_number_map_is_algebraic (c : Alg_100) : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 ((algebraicClosure.isAlgebraic ℚ ℂ).1 c)
theorem integral_over_subfield_of_etale {φ : S →+* R} (h : φ.Etale) (z : R →+* F) (k : Subfield F) (m : ∀ s, z (φ s) ∈ k) (r : R) : IsIntegral k (z r) := by
  letI := φ.toAlgebra
  letI := ((z.comp φ).codRestrict k m).toAlgebra
  letI := (z.comp φ).toAlgebra
  haveI : IsScalarTower S k F := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale S R := h
  haveI : Module.Finite k (k ⊗[S] R) := Algebra.FormallyUnramified.finite_of_free k _
  simpa using (IsIntegral.of_finite k (1 ⊗ₜ r : k ⊗[S] R)).map
    (Algebra.TensorProduct.lift (Algebra.ofId k F) (⟨z, fun _ => rfl⟩ : R →ₐ[S] F) fun _ _ => .all _ _)
theorem etale_finite_type {f : A →+* B} (h : f.Etale) : f.FiniteType := .of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2
open MvPolynomial in
theorem derivation_criterion_over_subfield (integral_ring_principle : valuation_derivative_bound_1) [CharZero F] {P : Subring F} (k : Subfield F) {n : ℕ} {t : Fin n → P} (h : BoundedThetaHom t) {d : Fin n → Derivation ℤ F F}
    (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) (scaled_product_le : ∀ i, ∀ a ∈ k, d i a = 0) :
    (eval₂Hom (inclusion (le_sup_right : k.toSubring ≤ P ⊔ _)) (inclusion le_sup_left ∘ t)).Etale := by
  obtain ⟨U, _, η, η', -, -, e, -, u, -⟩ := integral_ring_principle _ _ _ (MvPolynomial.map (Int.castRingHom k.toSubring)) (eval₂Hom (Int.castRingHom P) t)
  set f := eval₂Hom (inclusion (le_sup_right : k.toSubring ≤ P ⊔ _)) (inclusion le_sup_left ∘ t)
  obtain ⟨ζ, a, b⟩ := u _ f (inclusion le_sup_left) (ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [f])
  have s : Surjective ζ := fun ⟨x, m⟩ => by
    have : P ⊔ k.toSubring ≤ ζ.range.map (P ⊔ k.toSubring).subtype := sup_le (fun y w => ⟨_, ⟨_, RingHom.congr_fun b ⟨y, w⟩⟩, rfl⟩)
      fun y w => ⟨_, ⟨_, RingHom.congr_fun a (C ⟨y, w⟩)⟩, by simp [f]⟩
    obtain ⟨_, ⟨y, rfl⟩, w⟩ := this m
    exact ⟨y, Subtype.ext w⟩
  have i : AlgebraicIndependent k fun j => (t j).1 := algebraic_independence_of_dense_image (fun b => d b) (fun b => map_zero _) fun b p =>
    (residue_derivation_compatible_id (d b)).aeval_preserves_congruence (A := k) (b := b) (fun a => scaled_product_le b a a.2) (fun j => (t j).1) (fun j => by simp [dt, Pi.single_apply, apply_ite, eq_comm]) p
  letI := f.toAlgebra
  haveI : IsNoetherianRing (MvPolynomial (Fin n) k.toSubring) := inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin n) k))
  haveI : Algebra.FinitePresentation _ _ := RingHom.FinitePresentation.of_finiteType.1 (a ▸ (etale_finite_type (e h)).comp_surjective s : f.FiniteType)
  haveI : Algebra.FormallyUnramified _ _ := (a ▸ (RingHom.Etale.iff_flat_and_formallyUnramified.1 (e h)).2.1.comp (.of_surjective s) :
    f.FormallyUnramified)
  haveI : FaithfulSMul (MvPolynomial (Fin n) k.toSubring) ↥(P ⊔ k.toSubring) := (faithfulSMul_iff_algebraMap_injective _ _).2 (.of_comp
    (f := (P ⊔ k.toSubring).subtype) (by
      have : (P ⊔ k.toSubring).subtype.comp f = (aeval (R := k) fun j => (t j).1).toRingHom := ringHom_ext (by simp [f]; intros; rfl) (by simp [f])
      exact (congrArg (fun g : _ →+* F => Injective g) this).mpr i))
  haveI : IsIntegrallyClosed (MvPolynomial (Fin n) k.toSubring) := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) k))
  exact etale_of_formally_unramified
theorem null {k : Type} [Field k] {f : k →+* Q} (h : f.FiniteType) (e : k →+* ℂ) {I : Ideal Q} (n : I ≠ ⊤) :
    ∃ z : Q →+* ℂ, z.comp f = e ∧ ∀ a ∈ I, z a = 0 := by
  obtain ⟨J, m, l⟩ := I.exists_le_maximal n
  letI := Ideal.Quotient.field J
  letI := ((Ideal.Quotient.mk J).comp f).toAlgebra
  letI := e.toAlgebra
  haveI : Algebra.FiniteType k (Q ⧸ J) := h.comp_surjective Ideal.Quotient.mk_surjective
  haveI := finite_of_finite_type_of_isJacobsonRing k (Q ⧸ J)
  let g : (Q ⧸ J) →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk J), RingHom.ext g.commutes, fun a u => (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 (l u))).trans
    (map_zero g)⟩

section
open Polynomial
variable [Fintype ι]
def exists_computable_bound (a : ι → R) : R[X] := ∏ b, (X - C (a b))
theorem map_derivation_matrix_eq_sum_1 (f : R →+* S) (a : ι → R) : (exists_computable_bound a).map f = exists_computable_bound (f ∘ a) := by simp [exists_computable_bound, Polynomial.map_prod]
theorem linear_transfer_mem_ideal {L : Subring R} {a : ι → R} (h : ∀ b, a b ∈ L) (n : ℕ) : (exists_computable_bound a).coeff n ∈ L := by
  rw [show exists_computable_bound a = _ from (map_derivation_matrix_eq_sum_1 L.subtype fun b => ⟨a b, h b⟩).symm, coeff_map]; exact Subtype.prop _
theorem coeff_fixed_of_injective_reindexing {f : R →+* R} {a : ι → R} {φ : ι → ι} (i : Injective φ) (h : ∀ b, f (a b) = a (φ b)) (n : ℕ) :
    f ((exists_computable_bound a).coeff n) = (exists_computable_bound a).coeff n := by
  rw [← coeff_map, map_derivation_matrix_eq_sum_1, show f ∘ a = a ∘ φ from funext h]
  exact congrArg (coeff · n) ((Finite.injective_iff_bijective.1 i).prod_comp fun b => X - C (a b))
variable {P : Subring F} {μ : P →+* Q} {pr : ι → Q →+* F} (e : ∀ b, (pr b).comp μ = P.subtype) (i : ∀ q, (∀ b, pr b q = 0) → q = 0)
  (c : ∀ q n, (exists_computable_bound (pr · q)).coeff n ∈ P)
include i in
theorem exists_primitive_residue_multiple (I : Ideal Q) (h : I.IsPrime) : ∃ b, ∀ q, pr b q = 0 → q ∈ I :=
  let ⟨b, _, u⟩ := (h.inf_le' (s := Finset.univ) (f := fun b => RingHom.ker (pr b))).1 fun q m =>
    (i q fun b => Finset.inf_le (f := fun b => RingHom.ker (pr b)) (Finset.mem_univ b) m) ▸ zero_mem I
  ⟨b, u⟩
include e i c
theorem map_pow_and_aeval_of_map_mul_right (q : Q) : ∃ f : P[X], (f.Monic ∧ f.natDegree ≤ Fintype.card ι ∧ f.eval₂ μ q = 0) ∧ f.map P.subtype = exists_computable_bound (pr · q) := by
  obtain ⟨f, a, b, m⟩ := lifts_and_natDegree_eq_and_monic (f := P.subtype) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, c q n⟩, rfl⟩)
    (monic_prod_X_sub_C (pr · q) Finset.univ)
  refine ⟨f, ⟨m, b.le.trans (natDegree_finset_prod_X_sub_C_eq_card _ _).le, i _ fun b => ?_⟩, a⟩
  rw [hom_eval₂, e, eval₂_eq_eval_map, a, exists_computable_bound, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
theorem coordinate_derivative_of_simple_root {L : Subring F} (l : P ≤ L) (m : ∀ b q, pr b q ∈ L) (ev : L →+* ℂ) (z : Q →+* ℂ) (h : z.comp μ = ev.comp (inclusion l)) :
    ∃ b, ∀ q, z q = ev ⟨_, m b q⟩ := exists_ring_model_of_galois_rat_func (fun b => ev.comp ((pr b).codRestrict L (m b))) z fun q => by
  obtain ⟨f, ⟨-, -, a⟩, b⟩ := map_pow_and_aeval_of_map_mul_right e i c q
  have k : f.map (inclusion l) = exists_computable_bound fun b => ⟨_, m b q⟩ := map_injective L.subtype L.subtype_injective (by rw [Polynomial.map_map, map_derivation_matrix_eq_sum_1]; exact b)
  have := congrArg z a
  rw [hom_eval₂, h, ← eval₂_map, k, eval₂_eq_eval_map, map_derivation_matrix_eq_sum_1, map_zero, exists_computable_bound, eval_prod, Finset.prod_eq_zero_iff] at this
  exact this.imp fun b u => (by simpa [sub_eq_zero] using u.2 : z q = ev ⟨_, m b q⟩)
end

def valuation_of_directional_difference (σ : ℂ ≃+* ℂ) : Alg_100 →+* Alg_100 := (σ.toRingHom.comp (algebraMap Alg_100 ℂ)).codRestrict Alg_100 fun c =>
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)
theorem paired_frame_bound_of_det [Algebra Alg_100 F] {P : Subring F} {G : (ℂ ≃+* ℂ) → Prop} (g1 : G (.refl ℂ)) (exists_congruent_lift_of_small_coordinates : ∀ σ τ, G σ → G τ → G (σ.trans τ)) {O : Subring ℂ}
    (o : ∀ c, (∀ σ, G σ → σ c = c) → c ∈ O) {a : F} (m : a ∈ P ⊔ algebraic_relation_of_cofinite_specializations F ⊤) (h : ∀ σ, G σ → ∃ Ψ : F →+* F, (∀ s ∈ P, Ψ s = s) ∧
      (∀ c, Ψ (algebraMap Alg_100 F c) = algebraMap Alg_100 F (valuation_of_directional_difference σ c)) ∧ Ψ a = a) : a ∈ P ⊔ algebraic_relation_of_cofinite_specializations F O := by
  have m' : a ∈ (Algebra.adjoin P ((MonoidHom.mrange (algebraMap Alg_100 F) : Submonoid F) : Set F)).toSubmodule :=
    (sup_le (fun s u => Subalgebra.algebraMap_mem _ (⟨s, u⟩ : P)) (fun _ ⟨c, _, e⟩ => Algebra.subset_adjoin ⟨c, e⟩) :
      P ⊔ algebraic_relation_of_cofinite_specializations F ⊤ ≤ (Algebra.adjoin P ((MonoidHom.mrange (algebraMap Alg_100 F) : Submonoid F) : Set F)).toSubring) m
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at m'
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 m'
  choose c hc using fun i => (g i).2
  let U : Set (Fin n → Alg_100) := {x | ∃ σ, G σ ∧ valuation_of_directional_difference σ ∘ c = x}
  have fin : U.Finite := (Set.Finite.pi' fun i => (minpoly ℚ (c i)).rootSet_finite Alg_100).subset (by
    rintro _ ⟨σ, -, rfl⟩ i
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero ((algebraicClosure.isAlgebraic ℚ ℂ).1 _).isIntegral,
      (Polynomial.aeval_algHom_apply (valuation_of_directional_difference σ).toRatAlgHom _ _).trans (by simp)⟩)
  have := fin.fintype
  have : Nonempty U := ⟨⟨_, _, g1, rfl⟩⟩
  have k : ∀ x : U, a = ∑ i, (f i).1 * algebraMap Alg_100 F (x.1 i) := by
    rintro ⟨_, σ, u, rfl⟩
    obtain ⟨Ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h σ u
    rw [← projection_eq_of_bracket_eq_zero, ← e, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul Ψ _ _).trans (by rw [p1 _ (f i).2, ← hc, p2]; rfl)
  have k' : a = ∑ i, (f i).1 * algebraMap Alg_100 F ((∑ x : U, x.1 i) / Fintype.card U) := by
    have : CharZero F := (algebraMap Alg_100 F).charZero_iff (algebraMap Alg_100 F).injective |>.1 inferInstance
    simp only [map_div₀, map_sum, map_natCast, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm, ← Finset.sum_congr rfl fun x _ => k x, Finset.sum_const, nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm
  refine k' ▸ sum_mem fun i _ => mul_mem (le_sup_left (a := P) (f i).2) (le_sup_right (a := P) ⟨_, o _ fun σ u => ?_, rfl⟩)
  refine congrArg Subtype.val (show valuation_of_directional_difference σ ((∑ x : U, x.1 i) / Fintype.card U) = (∑ x : U, x.1 i) / Fintype.card U from ?_)
  rw [map_div₀, map_natCast, map_sum]
  exact congrArg (· / _) (((Finite.injective_iff_bijective (f := fun x : U => (⟨valuation_of_directional_difference σ ∘ x.1, let ⟨τ, w, e⟩ := x.2
    ⟨_, exists_congruent_lift_of_small_coordinates τ σ w u, e ▸ rfl⟩⟩ : U))).1 fun x y e => Subtype.ext ((valuation_of_directional_difference σ).injective.comp_left (congrArg Subtype.val e))).sum_comp fun x => x.1 i)
theorem eq_zero_of_forall_pow_dvd {p : ℕ} (h : IsHausdorff (Ideal.span {(p : A)}) A) {a : A} (d : ∀ k, (p : A) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.2 (d k)
theorem exists_integral_derivation_extension {p : ℕ} (n : p ≠ 0) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V)
    {a : ℂ} (m : a ∈ K) (m' : a ∈ V) (k : ℕ) : ∃ z : ℤ, (a - z) / p ^ k ∈ V := by
  induction k with
  | zero => exact ⟨0, by simpa⟩
  | succ k ih =>
    obtain ⟨z, u⟩ := ih
    obtain ⟨z', w⟩ := h _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)) u
    refine ⟨z + p ^ k * z', ?_⟩
    convert w using 1
    push_cast; field_simp; ring
theorem map_weighted_eval_sum_iff {n : ℕ} (f : A →+* B) {g : transform_compatible n A} (u : IsUnit g) : g⁻¹.map f = (g.map f)⁻¹ := (Matrix.inv_eq_left_inv (by
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 u), Matrix.map_one _ (map_zero f) (map_one f)])).symm
section
variable {L : Subring T} {h : T} (m : h ∈ L)
def weighted_projectors_mul_inverse : Subring T where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ L}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem u (pow_mem m k)) (mul_mem w (pow_mem m n)) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using neg_mem u⟩
theorem le_inverse_projector_bound : L ≤ weighted_projectors_mul_inverse m := fun a u => ⟨0, by simpa using u⟩
theorem exists_ring_hom_extending (u : IsUnit h) (μ : L →+* R) (w : IsUnit (μ ⟨h, m⟩)) : ∃ ν : weighted_projectors_mul_inverse m →+* R, ν.comp (inclusion (le_inverse_projector_bound m)) = μ := by
  letI := (inclusion (le_inverse_projector_bound m)).toAlgebra
  obtain ⟨g, e⟩ := u.exists_right_inv
  haveI : IsLocalization.Away (⟨h, m⟩ : L) (weighted_projectors_mul_inverse m) := .mk _ (.of_mul_eq_one ⟨g, 1, by simp [e]⟩ (Subtype.ext e))
    (fun ⟨a, n, k⟩ => ⟨n, ⟨_, k⟩, Subtype.ext (mul_comm _ _)⟩) fun a b k => ⟨0, congrArg _ (Subtype.ext (congrArg (·.1) k))⟩
  exact ⟨_, IsLocalization.Away.lift_comp _ w⟩
end
theorem exists_uniform_denominator_power_1 [Finite ι] {L : Subring T} {h a : ι → T} (m : ∀ b, h b ∈ L) (u : ∀ b, a b ∈ weighted_projectors_mul_inverse (m b)) : ∃ n : ℕ, ∀ b, h b ^ n * a b ∈ L := by
  choose n k using u
  obtain ⟨N, l⟩ := Finite.exists_le n
  exact ⟨N, fun b => by rw [← Nat.sub_add_cancel (l b), pow_add, mul_assoc]; exact mul_mem (pow_mem (m b) _) (k b)⟩

end finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
