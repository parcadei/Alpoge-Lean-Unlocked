import P.AlgebraicIndependentOfAdjoinEqTop_M20496

set_option autoImplicit false

namespace finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
open Polynomial

theorem exists_specialization_aeval_ne_zero {k R κ : Type} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R] [Algebra k R] [Finite κ] (z : κ → R)
    {P : MvPolynomial κ k} (h : MvPolynomial.aeval z P ≠ 0) : ∃ w : κ → k, MvPolynomial.aeval w P ≠ 0 ∧
      ∀ Q : MvPolynomial κ k, MvPolynomial.aeval z Q = 0 → MvPolynomial.aeval w Q = 0 := by
  by_contra! n
  exact h ((RingHom.ker_isPrime (MvPolynomial.aeval (R := k) z)).isRadical
    ((MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) _).le fun w hw => by_contra fun p =>
      (n w p).elim fun Q q => q.2 (hw Q q.1)))

theorem dvd_of_scale_roots_eval_zero {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B] (e : A →+* B) {P : A[X]} (m : P.Monic)
    {D x : A} (padic_field_derivation : e D ≠ 0) (h : e ((P.scaleRoots D).eval x) = 0) : e D ∣ e x := by
  set g := (algebraMap B (FractionRing B)).comp e
  have n : g D ≠ 0 := by simpa [g] using padic_field_derivation
  have z := scaleRoots_eval₂_mul (p := P) g (g x / g D) D
  rw [mul_div_cancel₀ _ n, eval₂_at_apply, show g _ = 0 from (congrArg (algebraMap B (FractionRing B)) h).trans (map_zero _)] at z
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := B) (K := FractionRing B) (x := g x / g D)
    ⟨P.map e, m.map e, by rw [eval₂_map]; exact (mul_eq_zero.1 z.symm).resolve_left (pow_ne_zero _ n)⟩
  exact ⟨y, IsFractionRing.injective B (FractionRing B) (by rw [map_mul, hy]; exact (mul_div_cancel₀ _ n).symm)⟩

open MvPolynomial in
theorem spec {k K B H : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra k B] [CommRing H] [IsDomain H] [Algebra K H] [Algebra k H] [IsScalarTower k K H] (j : B →ₐ[k] H)
    (ld : ∀ (ι : Type) (s : Finset ι) (c : ι → K) (x : ι → B), ∑ i ∈ s, c i • j (x i) = 0 → ∀ Λ : K →ₗ[k] k, ∑ i ∈ s, Λ (c i) • x i = 0)
    {f : H} {D : B} (padic_field_derivation : j D ≠ 0) (h : j D * f ∈ Submodule.span K (Set.range j)) {P : H[X]} (m : P.Monic)
    (hp : ∀ i, P.coeff i ∈ Submodule.span K (Set.range j)) (e : P.eval f = 0) : f ∈ Submodule.span K (Set.range j) := by
  by_contra n
  have lie_bracket_intertwining : ∀ y ∈ Submodule.span K (Set.range j), ∃ P : MvPolynomial K B, eval₂Hom (j : B →+* H) (algebraMap K H) P = y :=
    fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => exact hy.elim fun b e => ⟨.C b, (eval₂Hom_C _ _ _).trans e⟩
      | zero => exact ⟨0, map_zero _⟩
      | add a b _ _ ha hb => exact ⟨ha.choose + hb.choose, by rw [map_add, ha.choose_spec, hb.choose_spec]⟩
      | smul c a _ ha => exact ⟨.X c * ha.choose, by rw [map_mul, ha.choose_spec, eval₂Hom_X', Algebra.smul_def]⟩
  obtain ⟨x, hx⟩ := lie_bracket_intertwining _ h
  obtain ⟨P', rfl, -, m'⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 fun i => lie_bracket_intertwining _ (hp i)) m
  obtain ⟨s, q, W, e1, e2⟩ := exists_finset_rename₂ x ((P'.scaleRoots (.C D)).eval x)
  have E : ∀ q : MvPolynomial s B, eval₂Hom (j : B →+* H) (algebraMap K H) (rename Subtype.val q) =
      ∑ d ∈ q.support, MvPolynomial.aeval (Subtype.val : s → K) (MvPolynomial.monomial d (1 : k)) • j (q.coeff d) := fun q => by
    rw [eval₂Hom_rename, coe_eval₂Hom, eval₂_eq]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod, Algebra.smul_def, mul_comm]
  obtain ⟨φ, f1, f2⟩ := Submodule.exists_le_ker_of_notMem (p := (Submodule.span K (Set.range j)).map (LinearMap.mulLeft K (j D)))
    (v := j D * f) fun ⟨y, hy, e⟩ => n ((mul_left_cancel₀ padic_field_derivation e).subst (motive := (· ∈ Submodule.span K (Set.range j))) hy)
  obtain ⟨Λ', w, tez_100, twm_100⟩ : ∃ (Λ' : K →ₗ[k] k) (w : s → k),
      MvPolynomial.aeval w (∑ d ∈ q.support, Λ' (φ (j (q.coeff d))) • MvPolynomial.monomial d (1 : k)) ≠ 0 ∧
      ∀ Q : MvPolynomial s k, MvPolynomial.aeval (Subtype.val : s → K) Q = 0 → MvPolynomial.aeval w Q = 0 := by
    rw [← hx, e1, E, map_sum] at f1
    obtain ⟨Λ', u⟩ := exists_large_orbit_image_subset.exists_linear_form_preserving_nonvanishing (k := k) (s := q.support) (c := fun d => φ (j (q.coeff d)))
      (m := fun d => MvPolynomial.aeval (Subtype.val : s → K) (MvPolynomial.monomial d (1 : k)))
      (by simpa only [map_smul, smul_eq_mul, mul_comm] using f1)
    exact ⟨Λ', exists_specialization_aeval_ne_zero _ (by simpa only [map_sum, map_smul, algebraMap_smul] using u)⟩
  obtain ⟨Λ, lambda_eq_neg_smul_inverse⟩ : ∃ Λ : K →ₗ[k] k, ∀ Q : MvPolynomial s k, Λ (MvPolynomial.aeval (Subtype.val : s → K) Q) = MvPolynomial.aeval w Q :=
    ((LinearMap.range_dualMap_eq_dualAnnihilator_ker (MvPolynomial.aeval (R := k) (Subtype.val : s → K)).toLinearMap).ge
      ((Submodule.mem_dualAnnihilator (MvPolynomial.aeval (R := k) w).toLinearMap).2 twm_100)).imp fun _ e => LinearMap.congr_fun e
  obtain ⟨weighted_idempotent_presentation, aeval_tower_eq_eval_map, uniform_transport_condition⟩ : ∃ weighted_idempotent_presentation : MvPolynomial K B →+* B, weighted_idempotent_presentation (.C D) = D ∧ ∀ q : MvPolynomial s B, weighted_idempotent_presentation (rename Subtype.val q) =
      ∑ d ∈ q.support, MvPolynomial.aeval w (MvPolynomial.monomial d (1 : k)) • q.coeff d :=
    ⟨MvPolynomial.eval (Function.extend Subtype.val (algebraMap k B ∘ w) 0), MvPolynomial.eval_C _, fun q => by
      rw [eval_rename, Function.extend_comp Subtype.val_injective, eval_eq]
      simp [MvPolynomial.aeval_monomial, Finsupp.prod, Algebra.smul_def, mul_comm]⟩
  obtain ⟨y, hy⟩ : ∃ y, weighted_idempotent_presentation x = weighted_idempotent_presentation (.C D) * y := dvd_of_scale_roots_eval_zero weighted_idempotent_presentation m' (fun z => padic_field_derivation (by rw [← aeval_tower_eq_eval_map, z, map_zero])) (by
    have z := scaleRoots_eval₂_eq_zero (s := .C D) _ ((Polynomial.eval_map _ _).symm.trans e)
    rw [eval₂Hom_C, show (j : B →+* H) D * f = _ from hx.symm, eval₂_at_apply, e2, E] at z
    rw [e2, uniform_transport_condition]
    simpa only [lambda_eq_neg_smul_inverse] using ld _ _ _ _ z Λ)
  have z : Λ' (φ (j (weighted_idempotent_presentation x))) = 0 := by
    rw [hy, aeval_tower_eq_eval_map, map_mul, show φ (j D * j y) = 0 from f2 ⟨j y, Submodule.subset_span ⟨y, rfl⟩, rfl⟩, map_zero]
  rw [e1, uniform_transport_condition] at z
  exact tez_100 (by simpa only [map_sum, map_smul, LinearMap.map_smul_of_tower, smul_eq_mul, mul_comm] using z)

open MulAction Lagrange in
theorem polynomial_growth_and_local_extension {G B : Type} [Group G] [CommRing B] [MulSemiringAction G B] {θ : B} (fin : (orbit G θ).Finite) : ∃ P : B[X], P.Monic ∧
    (∀ g : G, g • P = P) ∧ P.eval θ = 0 ∧ (∀ (L : Type) [CommRing L] [IsDomain L] (ε : B →+* L), (∀ g : G, ε (g • θ) = ε θ → g • θ = θ) →
      ε (P.derivative.eval θ) ≠ 0) ∧ (∀ S : Subring B, (∀ g : G, g • θ ∈ S) → P.derivative.eval θ ∈ S ∧ ∀ i, P.coeff i ∈ S) ∧
      ∀ f : B, (∀ g : G, g • θ = θ → g • f = f) → ∃ Q : B[X], (∀ g : G, g • Q = Q) ∧ Q.eval θ = f * P.derivative.eval θ ∧
        ∀ S : Subring B, (∀ g : G, g • θ ∈ S ∧ g • f ∈ S) → ∀ i, Q.coeff i ∈ S := by
  classical
  obtain ⟨O, hO⟩ : ∃ O : Finset B, ∀ t, t ∈ O ↔ ∃ g : G, g • θ = t := ⟨fin.toFinset, fun t => fin.mem_toFinset⟩
  have h_mem_2069 : θ ∈ O := (hO θ).2 ⟨1, one_smul _ _⟩
  have st : ∀ (g : G) t, t ∈ O ↔ g • t ∈ O := fun g t => by
    simp only [hO]
    exact ⟨fun ⟨a, e⟩ => ⟨g * a, by rw [mul_smul, e]⟩, fun ⟨a, e⟩ => ⟨g⁻¹ * a, by rw [mul_smul, e, inv_smul_smul]⟩⟩
  have nd : ∀ (g : G) (s s' : Finset B), (∀ t, t ∈ s ↔ g • t ∈ s') → g • nodal s id = nodal s' id := fun g s s' h => by
    rw [nodal, Finset.smul_prod']
    exact Finset.prod_bijective _ (MulAction.bijective g) h fun t _ => by rw [smul_sub, smul_X, smul_C]; rfl
  have exists_monic_division_degree_bound : (nodal O id).derivative.eval θ = ∏ t ∈ O.erase θ, (θ - t) :=
    (eval_nodal_derivative_eval_node_eq (v := id) h_mem_2069).trans eval_nodal
  have affine_lie_morphism_of_torsion_fixed : ∀ S : Subring B, (∀ g : G, g • θ ∈ S) → ∀ s ⊆ O, nodal s id ∈ lifts S.subtype := fun S h s l =>
    prod_mem fun t ht => ((hO t).1 (l ht)).elim fun g e => ⟨X - C ⟨_, h g⟩, by simp [e]⟩
  have cf : ∀ (S : Subring B) (P : B[X]), P ∈ lifts S.subtype → ∀ i, P.coeff i ∈ S := fun S P h i =>
    ((lifts_iff_coeff_lifts _).1 h i).elim fun a e => e ▸ a.2
  refine ⟨nodal O id, nodal_monic, fun g => nd g _ _ (st g), eval_nodal_at_node (v := id) h_mem_2069, fun L _ _ ε h => ?_, fun S h => ?_,
    fun f h => ?_⟩
  · rw [exists_monic_division_degree_bound, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun t ht z => ?_
    obtain ⟨g, rfl⟩ := (hO t).1 (Finset.mem_of_mem_erase ht)
    exact Finset.ne_of_mem_erase ht (h g (sub_eq_zero.1 ((map_sub ε _ _).symm.trans z)).symm)
  · exact ⟨exists_monic_division_degree_bound ▸ prod_mem fun t ht => ((hO t).1 (Finset.mem_of_mem_erase ht)).elim fun g e =>
      sub_mem (one_smul G θ ▸ h 1) (e ▸ h g), cf S _ (affine_lie_morphism_of_torsion_fixed S h O subset_rfl)⟩
  · choose! a ha using fun t => (hO t).1
    have wd : ∀ g g' : G, g • θ = g' • θ → g • f = g' • f := fun g g' e => by
      rw [← inv_smul_eq_iff, ← mul_smul] at e ⊢
      exact h _ e
    refine ⟨∑ t ∈ O, C (a t • f) * nodal (O.erase t) id, fun g => ?_, ?_, fun S k => cf S _ (sum_mem fun t _ =>
      mul_mem ⟨C ⟨_, (k (a t)).2⟩, by simp⟩ (affine_lie_morphism_of_torsion_fixed S (fun g => (k g).1) _ (Finset.erase_subset _ _)))⟩
    · rw [Finset.smul_sum]
      refine Finset.sum_bijective _ (MulAction.bijective g) (st g) fun t ht => ?_
      rw [smul_mul', smul_C, ← mul_smul, wd _ (a (g • t)) (by rw [mul_smul, ha t ht, ha _ ((st g t).1 ht)]),
        nd g _ (O.erase (g • t)) fun u => by simp [← st g u]]
    · rw [eval_finset_sum, Finset.sum_eq_single_of_mem θ h_mem_2069 fun t _ n => by
        rw [eval_mul, show eval θ _ = 0 from eval_nodal_at_node (v := id) (Finset.mem_erase.2 ⟨n.symm, h_mem_2069⟩), mul_zero],
        eval_mul, eval_C, h _ (ha θ h_mem_2069), exists_monic_division_degree_bound, eval_nodal]
      rfl

theorem finite_index_fixed_vector_separation {G k V W : Type} [Group G] [Field k] [Infinite k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : G →* V →ₗ[k] V) (A : Subgroup G) [A.FiniteIndex] (e : V →ₗ[k] W)
    (h : ∀ g ∉ A, ∃ v, (∀ a ∈ A, ρ a v = v) ∧ e (ρ g v) ≠ e v) : ∃ v, (∀ a ∈ A, ρ a v = v) ∧ ∀ g, e (ρ g v) = e v → g ∈ A := by
  set U : Submodule k V := ⨅ a ∈ A, LinearMap.eqLocus (ρ a) .id
  have hU : ∀ v, v ∈ U ↔ ∀ a ∈ A, ρ a v = v := fun v => by simp [U]
  obtain ⟨v, wed_100⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun c : {c : G ⧸ A // c.out ∉ A} => (LinearMap.eqLocus (e.comp (ρ c.1.out)) e).comap U.subtype) fun c t =>
      (h _ c.2).elim fun v k => k.2 (t.ge (Submodule.mem_top (x := (⟨v, (hU v).2 k.1⟩ : U))))
  refine ⟨v, (hU _).1 v.2, fun g k => by_contra fun n => ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul A g
  refine wed_100 ⟨g, fun m => n ((mul_mem_cancel_right a.2).1 (ha ▸ m))⟩ ?_
  show e (ρ (g : G ⧸ A).out v) = e v
  rw [ha, map_mul, Module.End.mul_apply, (hU _).1 v.2 a a.2, k]

variable {R R' k σ : Type} [CommRing R] [CommRing R'] [Algebra R R'] [Field k] (ε : R' →+* k) (θ : R')
def Moc_103 : Subalgebra R R' where
  carrier := {f | ∃ u q : R[X], ε (aeval θ u) ≠ 0 ∧ f * aeval θ u = aeval θ q}
  mul_mem' := fun ⟨u, q, n, e⟩ ⟨u', q', n', e'⟩ => ⟨u * u', q * q', by simp [n, n'], by rw [map_mul, map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨u, q, n, e⟩ ⟨u', q', n', e'⟩ => ⟨u * u', q * u' + q' * u, by simp [n, n'], by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
  algebraMap_mem' a := ⟨1, C a, by simp, by simp⟩
variable {ε θ}

theorem mem_local_subgroup : θ ∈ Moc_103 (R := R) ε θ :=
  ⟨1, X, by simp, by simp⟩

theorem le_mul_of_difference_bound {θ' : R'} (h : θ ∈ Moc_103 (R := R) ε θ') : Moc_103 (R := R) ε θ ≤ Moc_103 ε θ' := fun f ⟨u, q, n, e⟩ => by
  have k := fun p : R[X] => Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton R θ (p := p))
  obtain ⟨u₁, q₁, n₁, e₁⟩ := k u
  obtain ⟨finite_index_system_data, q₂, n₂, e₂⟩ := k q
  exact ⟨q₁ * finite_index_system_data, q₂ * u₁, by simp [← e₁, n, n₁, n₂], by rw [map_mul, map_mul, ← e₁, ← e₂, ← e]; ring⟩

variable [Algebra R (MvPowerSeries σ k)] (hτ : ∀ a, MvPowerSeries.constantCoeff (algebraMap R (MvPowerSeries σ k) a) = ε (algebraMap R R' a))
include hτ

theorem constant_coeff_aeval_eq_map_aeval {s : MvPowerSeries σ k} (h : MvPowerSeries.constantCoeff s = ε θ) (u : R[X]) :
    MvPowerSeries.constantCoeff (aeval s u) = ε (aeval θ u) := by
  rw [aeval_def, aeval_def, hom_eval₂, hom_eval₂, h, show RingHom.comp _ _ = ε.comp _ from RingHom.ext hτ]

theorem simple_root_lift_unique {P : R[X]} (p0 : aeval θ P = 0) (p1 : ε (aeval θ P.derivative) ≠ 0) (ψ ψ' : Moc_103 (R := R) ε θ →ₐ[R] MvPowerSeries σ k)
    (h : ∀ a, MvPowerSeries.constantCoeff (ψ a) = ε a) (h' : ∀ a, MvPowerSeries.constantCoeff (ψ' a) = ε a) : ψ = ψ' := by
  set t : Moc_103 (R := R) ε θ := ⟨θ, mem_local_subgroup⟩
  have c : ∀ u : R[X], (aeval t u).1 = aeval θ u := fun u => (aeval_algHom_apply (Moc_103 ε θ).val t u).symm
  have r : ∀ χ : Moc_103 (R := R) ε θ →ₐ[R] MvPowerSeries σ k, (P.map (algebraMap R _)).eval (χ t) = 0 := fun χ => by
    rw [eval_map_algebraMap, aeval_algHom_apply, show aeval t P = 0 from Subtype.ext ((c P).trans p0), map_zero]
  have e : ψ t = ψ' t := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (r ψ) (r ψ')
    (by simp [MvPowerSeries.isUnit_iff_constantCoeff, h, h']) (by
      rw [derivative_map, eval_map_algebraMap, MvPowerSeries.isUnit_iff_constantCoeff, constant_coeff_aeval_eq_map_aeval hτ (h t)]; exact p1.isUnit)
  refine AlgHom.ext fun a => a.2.elim fun u ⟨q, n, k⟩ => mul_right_cancel₀ (b := ψ (aeval t u)) (fun z => n (by rw [← c, ← h, z, map_zero])) ?_
  have k' : a * aeval t u = aeval t q := Subtype.ext (by rw [MulMemClass.coe_mul, c, c]; exact k)
  rw [← map_mul, k', ← aeval_algHom_apply, ← aeval_algHom_apply, e, aeval_algHom_apply, aeval_algHom_apply, ← map_mul, k']

variable [Finite σ] [IsDomain R] [IsIntegrallyClosed R] [IsDomain R'] [FaithfulSMul R R'] [Algebra.IsIntegral R R']

theorem exists_simple_root_lift {P : R[X]} (p0 : aeval θ P = 0) (p1 : ε (aeval θ P.derivative) ≠ 0) :
    ∃ ψ : Moc_103 (R := R) ε θ →ₐ[R] MvPowerSeries σ k, ∀ a, MvPowerSeries.constantCoeff (ψ a) = ε a := by
  have i := Algebra.IsIntegral.isIntegral (R := R) θ
  have c0 := constant_coeff_aeval_eq_map_aeval hτ (MvPowerSeries.constantCoeff_C (σ := σ) (ε θ))
  obtain ⟨s, s1, s2⟩ : ∃ s : MvPowerSeries σ k, aeval s (minpoly R θ) = 0 ∧ MvPowerSeries.constantCoeff s = ε θ := by
    obtain ⟨Q, rfl⟩ := minpoly.isIntegrallyClosed_dvd i p0
    obtain ⟨s, a, b⟩ := HenselianRing.is_henselian (I := Ideal.span (Set.range MvPowerSeries.X)) _
      ((minpoly.monic i).map (algebraMap R (MvPowerSeries σ k))) (.C (ε θ)) (dist_le_of_observable_family_close.T.constant_of_etale_det_eq_zero (by simp [c0])) (IsUnit.map _ (by
        rw [derivative_map, eval_map_algebraMap, MvPowerSeries.isUnit_iff_constantCoeff, c0]
        exact Ne.isUnit fun z => p1 (by simp [z])))
    exact ⟨s, (eval_map_algebraMap _ _).symm.trans a, by simpa [sub_eq_zero] using dist_le_of_observable_family_close.T.constant_coeff_eq_zero_of_mem_span_vars b⟩
  obtain ⟨ψ, hψ⟩ := exists_large_orbit_image_subset.exists_ring_hom_of_fraction_relations (RingHom.kerLift_injective (aeval (R := R) θ).toRingHom) (Moc_103 (R := R) ε θ).val.toRingHom
    (Ideal.Quotient.lift _ (aeval (R := R) s).toRingHom fun u z => aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd i z) s1) fun ⟨f, u, q, n, e⟩ => ⟨Ideal.Quotient.mk _ q, Ideal.Quotient.mk _ u,
        MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((constant_coeff_aeval_eq_map_aeval hτ s2 u).trans_ne n)), e⟩
  replace hψ : ∀ a (q u : R[X]), a.1 * aeval θ u = aeval θ q → ψ a * aeval s u = aeval s q :=
    fun a q u => hψ a (Ideal.Quotient.mk _ q) (Ideal.Quotient.mk _ u)
  refine ⟨⟨ψ, fun a => by simpa using hψ (algebraMap R _ a) (C a) 1 (by simp)⟩, fun a => a.2.elim fun u ⟨q, n, e⟩ => mul_right_cancel₀ n ?_⟩
  rw [← map_mul ε, e, ← constant_coeff_aeval_eq_map_aeval hτ s2, ← constant_coeff_aeval_eq_map_aeval hτ s2, ← map_mul, ← hψ a q u e]
  rfl

theorem exists_simple_root_generator (loc : ∀ a b : R', ∃ θ : R', (∃ P : R[X], aeval θ P = 0 ∧ ε (aeval θ P.derivative) ≠ 0) ∧ a ∈ Moc_103 (R := R) ε θ ∧
    b ∈ Moc_103 (R := R) ε θ) : ∃! ψ : R' →ₐ[R] MvPowerSeries σ k, ∀ a, MvPowerSeries.constantCoeff (ψ a) = ε a := by
  let ι := {θ : R' // ∃ P : R[X], aeval θ P = 0 ∧ ε (aeval θ P.derivative) ≠ 0}
  have un := fun i : ι => simple_root_lift_unique hτ i.2.choose_spec.1 i.2.choose_spec.2
  choose ψ hψ using fun i : ι => exists_simple_root_lift hτ i.2.choose_spec.1 i.2.choose_spec.2
  choose n hn using fun a => show ∃ i : ι, a ∈ Moc_103 (R := R) ε i.1 from (loc a a).elim fun θ h => ⟨⟨θ, h.1⟩, h.2.1⟩
  have cp : ∀ (i j : ι) (l : Moc_103 (R := R) ε i.1 ≤ Moc_103 ε j.1) a h, ψ i ⟨a, h⟩ = ψ j ⟨a, l h⟩ := fun i j l a h =>
    AlgHom.congr_fun (un i _ ((ψ j).comp (Subalgebra.inclusion l)) (hψ i) fun a => hψ j _) ⟨a, h⟩
  have c : ∀ (i : ι) a h, ψ (n a) ⟨a, hn a⟩ = ψ i ⟨a, h⟩ := fun i a h => (loc (n a).1 i.1).elim fun θ t =>
    (cp _ ⟨θ, t.1⟩ (le_mul_of_difference_bound t.2.1) _ _).trans (cp _ ⟨θ, t.1⟩ (le_mul_of_difference_bound t.2.2) _ _).symm
  exact existsUnique_of_exists_of_unique ⟨⟨⟨⟨⟨fun a => ψ (n a) ⟨a, hn a⟩, map_one (ψ (n 1))⟩, fun a b => (loc a b).elim fun θ t =>
    (c ⟨θ, t.1⟩ _ _).trans ((map_mul (ψ ⟨θ, t.1⟩) ⟨a, t.2.1⟩ ⟨b, t.2.2⟩).trans (congrArg₂ (· * ·) (c _ _ _).symm (c _ _ _).symm))⟩,
    map_zero (ψ (n 0)), fun a b => (loc a b).elim fun θ t => (c ⟨θ, t.1⟩ _ _).trans ((map_add (ψ ⟨θ, t.1⟩) ⟨a, t.2.1⟩
      ⟨b, t.2.2⟩).trans (congrArg₂ (· + ·) (c _ _ _).symm (c _ _ _).symm))⟩, fun r => (ψ _).commutes r⟩, fun a => hψ _ _⟩
    fun χ χ' h h' => AlgHom.ext fun a => AlgHom.congr_fun (un (n a) (χ.comp (Moc_103 ε _).val) (χ'.comp (Moc_103 ε _).val) (fun a => h a)
      fun a => h' a) ⟨a, hn a⟩

end finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
