import P.ExistsNsmulMemLatticeSpan_M11612
import P.TendstoOfFlatValuationTransfer_M00576
import P.ValuationPowDegreeLeOfTotalDegreeLe_M26734
import P.DerivEvalEqSumLinearCoeffMulDeriv_M54552
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration TensorProduct
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' : RingExtensionWithParameters p W m}

theorem conjugate_period_lattice_of_compatible_1 {a b : A} : mk (differential_lie_comparison_reindex p A) a = mk (differential_lie_comparison_reindex p A) b ↔ (p : A) ∣ a - b := Ideal.Quotient.eq.trans mem_span_singleton
abbrev map_mod_principal (f : A →+* B) : A ⧸ differential_lie_comparison_reindex p A →+* B ⧸ differential_lie_comparison_reindex p B := Ideal.quotientMap _ f (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence f)
theorem invariant_siegel_family_of_exp_action (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, i.comp g = F :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), RingHom.ext fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem factorial_mem_prime_of_log_norm_bound {β : A →+* B} (s : IsSaturated_1 p β) (F : S →+* B ⧸ differential_lie_comparison_reindex p B) (k : ∀ v, ∃ a, F v = mk _ (β a)) :
    ∃ g : S →+* A ⧸ differential_lie_comparison_reindex p A, (map_mod_principal β).comp g = F :=
  invariant_siegel_family_of_exp_action _ (Ideal.quotientMap_injective' (f := β) (I := differential_lie_comparison_reindex p B) (J := differential_lie_comparison_reindex p A) fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) F fun v =>
    (k v).elim fun a e => ⟨mk _ a, e.symm⟩
theorem ring_condition_of_factorization {i : A →+* B} {f : A ⧸ differential_lie_comparison_reindex p A →+* S} {q : B →+* S} (h : f.Etale) (s : Function.Surjective q)
    (k : RingHom.ker q = differential_lie_comparison_reindex p B) (e : q.comp i = f.comp (mk _)) : ring_hom_condition_1 p i := by
  let ε := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  exact ⟨ε.symm.toRingHom.comp f, RingHom.Etale.respectsIso.1 f ε.symm h, RingHom.ext fun a =>
    ε.symm_apply_eq.2 (DFunLike.congr_fun e a).symm⟩
theorem etale_injective [IsDomain A] [Nontrivial B] {f : A →+* B} (h : f.Etale) : Function.Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective A B
theorem prime_eq_bot_of_comap_le_ker [IsDomain B] {f : A →+* B} (h : f.Etale) {Q : Ideal B} [Q.IsPrime] (e : Q.comap f ≤ RingHom.ker f) : Q = ⊥ := by
  algebraize [f]
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) e)).symm
theorem exists_fiber_sum_ge_div {ι : Type*} [Finite ι] (d : U.auxiliary_matrix_minor) {𝒪} (h : U.polynomial_ideal_point_set_condition 𝒪) (T : ι → Set (U.S →+* W)) (k : ∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → ∃ i, z ∈ T i) :
    ∃ i, U.polynomial_ideal_point_set_condition (T i) := by
  cases nonempty_fintype ι
  by_contra n
  simp only [not_exists, RingExtensionWithParameters.polynomial_ideal_point_set_condition, not_forall] at n
  choose f a b using n
  obtain ⟨i, -, c⟩ := (Ideal.IsPrime.prod_mem_iff (hp := d)).1 (mem_span_singleton.2 (h (∏ i, f i) fun z s o => by
    obtain ⟨i, t⟩ := k z s o
    exact (a i z s t).trans (map_dvd z (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))))
  exact b i (mem_span_singleton.1 c)
theorem exists_filtered_section_mem (d : U.auxiliary_matrix_minor) {𝒪} (h : U.polynomial_ideal_point_set_condition 𝒪) : ∃ z ∈ U.FilteredRationalSection, z ∈ 𝒪 := by
  by_contra n
  exact d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 (h 1 fun z a b => absurd ⟨z, a, b⟩ n)))
theorem ideal_point_condition_of_pullback {π 𝒪} (a : SurjectiveParabolicLieEndomorphism U V π) (s : IsSaturated_1 p π) (h : V.polynomial_ideal_point_set_condition {z | z.comp π ∈ 𝒪}) : U.polynomial_ideal_point_set_condition 𝒪 :=
  fun f u => s f (h _ fun z b c => u (z.comp π) ((a.sec_103 z).trans b) c)
variable (w : FourierJacobiConditions p W)
include w
theorem ideal_point_condition_restrict_unit (d : U.auxiliary_matrix_minor) {𝒪} (h : U.polynomial_ideal_point_set_condition 𝒪) {f} (n : ¬ (p : U.S) ∣ f) : U.polynomial_ideal_point_set_condition {z | z ∈ 𝒪 ∧ IsUnit (z f)} := fun g u =>
  mem_span_singleton.1 ((d.mem_or_mem (mem_span_singleton.2 (h (f * g) fun z s o => by
    rw [map_mul]
    by_cases c : (p : W) ∣ z f
    exacts [c.mul_right _, (u z s ⟨o, is_unit_of_not_dvd w.2.1 w.2.2.1 c⟩).mul_left _]))).resolve_left fun c => n (mem_span_singleton.1 c))
theorem exists_column_choice_for_det_product (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (h : U.S) {P : Ideal U.S} (q : P.IsPrime) (n : h ∉ P) (coordinate_components_invariant_1 : (p : U.S) ∈ P) (k : ∀ a ∈ P, (p : U.S) ∣ h * a) :
    ∃ (V : RingExtensionWithParameters p W m) (π : _), SurjectiveParabolicLieEndomorphism U V π ∧ V.auxiliary_matrix_minor ∧ IsUnit (π h) ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (differential_lie_comparison_reindex p T) T →
      IsUnit (u h) → ∃ z : V.S →+* T, z.comp π = u := by
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := (eval_sum_smul_basis p W m U w).2.2.2.2.1 h
  have i : ∀ a, (p : V.S) ∣ π a → a ∈ P := fun a c => (h4 a c).elim fun k c =>
    (q.mem_or_mem (P.mem_of_dvd c coordinate_components_invariant_1)).resolve_left fun u => n (q.mem_of_pow_mem _ u)
  have j : ∀ a b k, (p : V.S) ∣ π h ^ k * b - π a → a ∈ P → b ∈ differential_lie_comparison_reindex p V.S := fun a b l c u => mem_span_singleton.2
    ((h2.pow l).dvd_mul_left.1 ((dvd_sub_left (h2.dvd_mul_left.1 (map_mul π h a ▸ prime_dvd_map π (k a u)))).1 c))
  refine ⟨V, π, h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (i 1 (mem_span_singleton.1 (t.ge trivial)))), fun {a b} c => ?_⟩, h2,
    fun T _ u c t => (h5 T u c t).exists⟩
  obtain ⟨a', k, ha⟩ := h3 a
  obtain ⟨b', l, hb⟩ := h3 b
  refine (q.mem_or_mem (i (a' * b') ?_)).imp (j _ _ _ ha) (j _ _ _ hb)
  convert dvd_sub (dvd_sub ((mem_span_singleton.1 c).mul_left (π h ^ k * π h ^ l)) (ha.mul_right (π h ^ l * b))) (hb.mul_left (π a')) using 1
  rw [map_mul]; ring
theorem exists_unit_of_maximal_ideal (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (U : RingExtensionWithParameters p W m) : ∃ (n : ℕ) (ε : Fin n → U.S) (V : Fin n → RingExtensionWithParameters p W m) (π : ∀ i, U.S →+* (V i).S),
    (∀ (A : Type) [CommRing A] (z : U.S →+* A), comm_ring_condition p A → (differential_lie_comparison_reindex p A).IsMaximal → ∃ i, IsUnit (z (ε i))) ∧ ∀ i, SurjectiveParabolicLieEndomorphism U (V i) (π i) ∧ (V i).auxiliary_matrix_minor ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T),
      IsAdicComplete (differential_lie_comparison_reindex p T) T → IsUnit (u (ε i)) → ∃ z : (V i).S →+* T, z.comp (π i) = u := by
  obtain ⟨n, ε, o, pr⟩ := (eval_sum_smul_basis p W m U w).2.2.2.2.2
  choose V π a b _ c using fun i => exists_column_choice_for_det_product w eval_sum_smul_basis (ε i) (pr i) (fun u => (pr i).ne_top (Ideal.eq_top_of_isUnit_mem _
    (add_mem (Ideal.subset_span (.inr rfl)) u) (by rw [sub_add_cancel]; exact isUnit_one))) (Ideal.subset_span (by simp)) fun a u => by
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 u
      exact ⟨ε i * x, by linear_combination (-y) * (o.idem i).eq⟩
  refine ⟨n, ε, V, π, fun A _ z q r => ?_, fun i => ⟨a i, b i, c i⟩⟩
  by_contra k
  refine r.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  rw [← map_one z, ← o.complete, map_sum]
  exact Finset.dvd_sum fun i _ => by_contra fun t => k ⟨i, is_unit_of_not_dvd q r t⟩
theorem saturated_of_determinant_equations (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (d : U.auxiliary_matrix_minor) {z θ} (s : z ∈ U.FilteredRationalSection) (h : U.determinant_product_equations z θ) : IsSaturated_1 p θ := fun r c => by
  obtain ⟨t, a, b⟩ := (eval_sum_smul_basis p W m U w z s).2 θ h r 0 (Ideal.span_mono (by simp) (mem_span_singleton.2 c))
  rw [Ideal.span_pair_comm, Ideal.span_insert_zero] at b
  exact mem_span_singleton.1 ((d.mem_or_mem b).resolve_left fun u =>
    w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence z u) a))
theorem linear_independent_powers_of_le_minpoly_degree (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : mv_polynomial_integrality) {ι : Type} (V : ι → RingExtensionWithParameters p W m) (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, SurjectiveParabolicLieEndomorphism U (V i) (π i)) (s : Finset ι) :
    ∃ (T : RingExtensionWithParameters p W m) (τ : U.S →+* T.S) (ρ : ∀ i ∈ s, (V i).S →+* T.S), SurjectiveParabolicLieEndomorphism U T τ ∧ (∀ i a, (ρ i a).comp (π i) = τ) ∧
      ∀ (A : Type) [CommRing A] (u : U.S →+* A) (v : ∀ i, (V i).S →+* A), IsAdicComplete (differential_lie_comparison_reindex p A) A → (∀ i, (v i).comp (π i) = u) →
        ∃ z : T.S →+* A, z.comp τ = u ∧ ∀ i a, z.comp (ρ i a) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, .id _, fun _ a => absurd a (by simp), SurjectiveParabolicLieEndomorphism.analytic_at_matrix_of, by simp, fun A _ u _ _ _ => ⟨u, rfl, by simp⟩⟩
  | insert j s n ih =>
    obtain ⟨T, τ, ρ, a, b, c⟩ := ih
    obtain ⟨T', α, β, d, -, e, f⟩ := prod_map_permuted_ratio w eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis a (h j)
    have : ∀ i ∈ insert j s, ∃ r : (V i).S →+* T'.S, r.comp (π i) = α.comp τ ∧ ∀ (A : Type) [CommRing A] (v : ∀ i, (V i).S →+* A)
        (z : T'.S →+* A), (∀ i a, (z.comp α).comp (ρ i a) = v i) → z.comp β = v j → z.comp r = v i := fun i k => by
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [⟨β, e, fun _ _ _ _ _ t => t⟩, ⟨α.comp (ρ i k), by rw [RingHom.comp_assoc, b], fun _ _ _ _ t _ => t i k⟩]
    choose r r1 r2 using this
    refine ⟨T', α.comp τ, r, a.comp d, r1, fun A _ u v k l => ?_⟩
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := c A u v k l
    obtain ⟨y, rfl, y2⟩ := f A z (v j) k ((l j).trans map_zeta_ratio_inv_action.symm)
    exact ⟨y, map_zeta_ratio_inv_action, fun i a => r2 i a A v y determinant_product_equations_of_fintype y2⟩
theorem exists_compatible_dual_derivation (eval_sum_smul_basis : mv_polynomial_integrality) (θ : U.S →+* A) (h : IsHausdorff (differential_lie_comparison_reindex p A) A) (δ : Fin m → DualDerivationBasis A)
    (k : ∀ i l, δ i (θ (U.t l)) = if i = l then 1 else 0) (d : DualDerivationBasis U.S) : ∃ d' : DualDerivationBasis A, ∀ f, d' (θ f) = θ (d f) := by
  obtain ⟨-, c, -, b, -⟩ := eval_sum_smul_basis p W m U w
  refine ⟨∑ i, θ (d (U.t i)) • δ i, fun f => ?_⟩
  rw [b A θ _ h, show d f = _ from b U.S (.id _) d U.pad.2.toIsHausdorff f, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact congrArg _ ((congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => θ (d (U.t i)) • δ i) Finset.univ) _).trans (by simp [k]))
theorem scaled_product_le (eval_sum_smul_basis : mv_polynomial_integrality) (θ : U.S →+* A) (h : IsHausdorff (differential_lie_comparison_reindex p A) A) (d : DualDerivationBasis A) (c : W) : d (θ (U.j c)) = 0 := by
  obtain ⟨-, δ, a, b, -⟩ := eval_sum_smul_basis p W m U w
  rw [b A θ d h]; simp [(a _).1]
theorem saturated_of_etale_coordinates (d : U.auxiliary_matrix_minor) [IsDomain (R ⧸ differential_lie_comparison_reindex p R)] {t : Fin m → R} {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i)
    (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ differential_lie_comparison_reindex p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) : IsSaturated_1 p x := fun r c => by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := U.exists_unique_adic_variable_lift
  haveI : Fact p.Prime := ⟨w.1⟩
  haveI := w.2.2.1
  have ker : RingHom.ker (MvPolynomial.map (σ := Fin m) (mk (differential_lie_comparison_reindex p W))) = differential_lie_comparison_reindex p (MvPolynomial (Fin m) W) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : (differential_lie_comparison_reindex p (MvPolynomial (Fin m) W)).IsPrime := ker ▸ RingHom.ker_isPrime _
  haveI := CharP.quotient W p fun u => w.2.2.1.ne_top (Ideal.span_singleton_eq_top.2 u)
  haveI := RingHom.ker_isPrime (map_mod_principal (p := p) x)
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((prime_eq_bot_of_comap_le_ker f1 (Q := RingHom.ker (map_mod_principal x)) fun a u => ?_).le
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 c) : map_mod_principal x (mk _ r) = 0)))
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  have e : ((map_mod_principal x).comp f).comp (MvPolynomial.map (Int.castRingHom _)) = (g.comp (mk _)).comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [g2, f2, k]
  have := ker.ge (Ideal.Quotient.eq_zero_iff_mem.1 ((injective_iff_map_eq_zero g).1 (etale_injective g1) _
    ((DFunLike.congr_fun e a).symm.trans u)))
  rw [RingHom.mem_ker, MvPolynomial.map_map, Subsingleton.elim ((mk (differential_lie_comparison_reindex p W)).comp _)
    ((ZMod.castHom dvd_rfl (W ⧸ differential_lie_comparison_reindex p W)).comp (Int.castRingHom _)), ← MvPolynomial.map_map] at this
  rw [(injective_iff_map_eq_zero _).1 (MvPolynomial.map_injective _ (RingHom.injective _)) _ this]
  exact zero_mem _
theorem uniform_points_of_dehomogenization_2 (ex : uni_109) (el : polynomial_integrality_principle) {π} (a : SurjectiveParabolicLieEndomorphism U V π) (s : IsSaturated_1 p π) (C : Subring R) (c : C.subtype.Etale) (y : R →+* V.S ⧸ differential_lie_comparison_reindex p V.S)
    (h : ∀ r ∈ C, ∃ u, y r = mk _ (π u)) : ∃ (T : RingExtensionWithParameters p W m) (τ : U.S →+* T.S) (l : T.S →+* V.S), SurjectiveParabolicLieEndomorphism U T τ ∧ l.comp τ = π ∧
      (∀ r, ∃ v, y r = mk _ (l v)) ∧ ∀ Z : Subring (V.S ⧸ differential_lie_comparison_reindex p V.S), (∀ u, mk _ (π u) ∈ Z) → (∀ r, y r ∈ Z) → ∀ v, mk _ (l v) ∈ Z := by
  obtain ⟨χ, hχ⟩ := factorial_mem_prime_of_log_norm_bound s (y.comp C.subtype) fun r => h r.1 r.2
  letI := χ.toAlgebra
  letI := (y.comp C.subtype).toAlgebra
  haveI : Algebra.Etale C R := c
  have exists_unique_adic_variable_lift : (algebraMap (U.S ⧸ differential_lie_comparison_reindex p U.S) ((U.S ⧸ differential_lie_comparison_reindex p U.S) ⊗[C] R)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨B, _, i, q, evr_100, blm_100, def_100, par_102⟩ := ex p U.S _ _ U.pad.1 exists_unique_adic_variable_lift
  let M := Algebra.TensorProduct.productMap (R := C) ⟨map_mod_principal π, DFunLike.congr_fun hχ⟩ ⟨y, fun _ => rfl⟩
  have hM : ∀ u r, M (u ⊗ₜ r) = map_mod_principal π u * y r := fun _ _ => rfl
  obtain ⟨l, ⟨l1, exists_square_decomposition_of_quartic⟩, -⟩ := el p U.S B V.S i w.1 evr_100 (ring_condition_of_factorization exists_unique_adic_variable_lift blm_100 def_100 par_102) _ V.pad.2 (Ideal.mem_span_singleton_self _) π
    (M.toRingHom.comp q) (by
      rw [RingHom.comp_assoc, par_102]
      exact RingHom.ext fun u => (hM (mk _ u) 1).trans (by rw [map_one, mul_one]; rfl))
  have exi_119 : ∀ v, mk _ (l v) = M (q v) := DFunLike.congr_fun l1
  refine ⟨U.up i evr_100 (ring_condition_of_factorization exists_unique_adic_variable_lift blm_100 def_100 par_102), i, l, ⟨rfl, fun _ => rfl⟩, exists_square_decomposition_of_quartic, fun r => (blm_100 (1 ⊗ₜ r)).imp fun v e =>
    ((exi_119 v).trans (by rw [e, hM, map_one, one_mul])).symm, fun Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype v => (congrArg (· ∈ Z) (exi_119 v)).mpr ?_⟩
  generalize q v = t
  induction t with
  | tmul u r => obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u; exact mul_mem (map_zeta_ratio_inv_action u) (determinant_product_equations_of_fintype r)
  | add u v a b => rw [map_add]; exact add_mem a b
omit w
theorem etale_reduction_of_etale_coordinates {t : Fin m → R} (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ differential_lie_comparison_reindex p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) :
    ring_hom_condition_1 p (MvPolynomial.eval₂Hom (Int.castRingHom R) t) := by
  obtain ⟨f, f1, f2⟩ := h
  let ε := (Ideal.quotEquivOfEq (show differential_lie_comparison_reindex p (MvPolynomial (Fin m) ℤ) = RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective))
  exact ⟨f.comp ε.toRingHom, RingHom.Etale.respectsIso.2 f ε f1, MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
    show f (MvPolynomial.map (Int.castRingHom (ZMod p)) (.X i)) = mk _ (MvPolynomial.eval₂Hom _ t (.X i))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', f2]⟩

variable {n l m' : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {R' : Type} [CommRing R'] {θ : A →+* B} {g : transform_compatible n A}
theorem exists_pairing_cone_filtration {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} (i : Function.Injective θ) {d : DualDerivationBasis A} {d' : DualDerivationBasis B} (k : ∀ f, d' (θ f) = θ (d f)) {x y}
    (h : differential_transform_compatible H a b d' (θ.comp x) (θ.comp y) (g.map θ)) : differential_transform_compatible H a b d x y g := Matrix.map_injective i (by
  have s : ∀ {m : ℕ} (c : Fin m → A) (v : Fin m → complex_coordinate_condition n A), θ ∘ (∑ j, c j • v j) = ∑ j, θ (c j) • θ ∘ v j := fun c v =>
    funext fun r => by simp
  simp only [differential_transform_compatible, RingHom.comp_apply, k] at h
  simp only [Matrix.map_add _ (map_add θ), Matrix.map_mul, ← map_matrix_ad, s]
  rwa [show (g.map d).map θ = (g.map θ).map d' from Matrix.ext fun _ _ => (k _).symm])
theorem transformation_condition_of_mem (G : RankedValueSpace.BoundedLieFiltration.PairedRepresentationBounds H μ A) (i : Function.Injective θ) (h : ProductFieldAutomorphism H.L (g.map θ)) : ProductFieldAutomorphism H.L g :=
  ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (x := (gᵀ * scaled_mul_mem_filtration H.L A).det) (by
    rw [← det_mul, show gᵀ * scaled_mul_mem_filtration H.L A * g = scaled_mul_mem_filtration H.L A from Matrix.map_injective i (by
      simp only [Matrix.map_mul, map_scaled_matrix, transpose_map]; exact L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.2 (mul_nonsing_inv _ (dyadic_weighted_fiber_estimate h.1)))]
    exact G.k)), fun x => Matrix.map_injective i (by simp only [Matrix.map_mul, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec]; exact h.2 _)⟩

end finite_scale_index.period_coordinate_list.polynomial_base
