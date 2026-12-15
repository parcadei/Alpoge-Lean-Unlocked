import P.ModelLiftingPrinciples_M55303

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField Height IntermediateField Filter witt_homogeneous_certificate

theorem number_field_valuation_principle : local_bound_condition := by
  intro g ex ap bounded_aeval_int fa ch Φ χ u n N 𝒰 E L _ _ _ _ K _ e q W p z G a he h
  obtain ⟨⟨Ω, _, ℓ, hl⟩, m⟩ := g.witt_field_condition_3 𝒰 L
  obtain ⟨c0, ψ, hψ⟩ := m E K Ω e ℓ (fun k => algebraMap _ _) he hl
  have := c0 fun _ => inferInstance
  let _ := ψ.toAlgebra
  choose p' hp using fun j => ex Φ.toSchemeFamilyOverRationals 𝒰 E K e (fun k => p k j) he
  obtain ⟨Q, hQ⟩ := ex Φ.toSchemeFamilyOverRationals 𝒰 L Ω ℓ q hl
  have exi_122 := bounded_aeval_int _ 𝒰 E K e _ he L Ω ℓ _ ψ q _ Q hl hψ (fun k => (h k).1.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1) (hp 0) hQ
  have mU := fun k => Φ.X.basicOpen_le _ (h k).2.2
  choose t ρ _ r1 r2 add_le_mul_add_div using fun k => ch _ χ.toFinitePadicDifferentialData _ _ _ _ (h k).1.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1 (mU k)
  obtain ⟨_, ρ', -, s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := ch _ χ.toFinitePadicDifferentialData K Ω _ Q exi_122 ((hQ.1 _).2 (.of_forall mU))
  obtain ⟨M, hM⟩ := g.witt_absolute_value_bound _ _ χ.δ χ.delta_condition u
  have e1 := (g.homogeneous_polynomial_condition_2 𝒰 E L K Ω e ℓ he hl hψ _ _ u _ M N t ρ (fun i k => z k i) G
    (χ.delta_condition.elim fun _ P => P.elim fun P _ => P.toGenerators.finiteType) hM fun k => ⟨(h k).1.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2.2.1,
      ⟨r2 k, (add_le_mul_add_div k).trans (h k).1.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2.1⟩, by
        obtain ⟨φ, f1, f2⟩ := (g.dedekind_integrality _ _ (q k)).1
        obtain ⟨v, w⟩ := (f1 _ _).1 (r1 k (χ.δ u))
        exact w ▸ (f2 _).2 (((g.witt_integrality _).2.2 _ χ.mem _ _ (mU k)).2.2 (h k).2.2), (h k).2.1.1⟩).2
  rw [show (fun b => ℓ fun k => ρ k b) = ρ' from funext fun b => by
    obtain ⟨φ, f1, -⟩ := (g.dedekind_integrality _ _ Q).1
    exact ((f1 _ _).1 ((hQ.2 _ _).2 (.of_forall fun k => r1 k b))).2.symm.trans ((f1 _ _).1 (s1 b)).2, mul_vec_eq_zero_of_det_ne_zero] at e1
  obtain ⟨T, eT⟩ : ∃ T, adjoin K (specialization_at_marked_point Q) = T := ⟨_, rfl⟩
  obtain ⟨f670928, fa⟩ := fa T Ω (algebraMap T Ω)
  obtain ⟨q', rfl⟩ := fa _ Q fun w v => ⟨⟨w, eT.le (subset_adjoin _ _ v)⟩, rfl⟩
  have eigenvalue_valuation_eq_of_integral_left_mul := ((g.dedekind_integrality _ _ q').2.2 Ω (algebraMap T Ω)).2
  have sum_vanishes_iff_on_uniqueness_sets : ∀ S : Set T, adjoin K (Subtype.val '' S) = T → adjoin K S = ⊤ := fun S v =>
    lift_injective T (by rw [lift_adjoin, IntermediateField.lift_top, v])
  choose O hO _ using fun j => g.valuation_condition_15 𝒰 L Ω ℓ (fun k _ => W k j) hl fun k => ⟨fun _ _ => le_rfl, fun _ _ _ a _ => mul_mem a,
    fun _ _ _ a _ => add_mem a, (W k j).mem_or_inv_mem, fun N => by simpa using ((h k).1.derivation_minor_specialises j).1 ((N : ℕ) : E k)⁻¹⟩
  simp only [exists_const, SetLike.mem_coe] at hO
  have lt : ∀ j (x : T) w (c : ∀ k, E k), x.1 = ℓ w → (∀ᶠ k in 𝒰, (W k j).valuation (w k - algebraMap _ _ (c k)) < 1) →
      ((O j).comap (algebraMap T Ω)).valuation (x - algebraMap K T (e c)) < 1 := fun j x w c v1 v2 => by
    have v3 : algebraMap T Ω (x - algebraMap K T (e c)) = ℓ fun k => w k - algebraMap _ _ (c k) :=
      (congrArg₂ (· - ·) v1 (hψ c)).trans (map_sub ℓ _ _).symm
    simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at v2 ⊢
    refine or_iff_not_imp_left.2 fun n v => ?_
    rw [← map_eq_zero (algebraMap T Ω), v3, hl.2, ← Ultrafilter.eventually_not] at n
    rw [ValuationSubring.mem_comap, map_inv₀, v3, inv_eq_of_mul_eq_one_right (b := ℓ fun k => (w k - algebraMap _ _ (c k))⁻¹) (by
      rw [← map_mul, ← map_one ℓ, ← sub_eq_zero, ← map_sub, hl.2]
      exact n.mono fun k a => sub_eq_zero.2 (mul_inv_cancel₀ a)), hO] at v
    obtain ⟨k, a1, a2, a3⟩ := (n.and (v.and v2)).exists
    exact a3.elim a1 (· a2)
  obtain ⟨G', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := g.witt_polynomial_condition_2 𝒰 E L K Ω e ℓ he hl hψ N G fun k => ⟨(h k).2.1.1.2.1, (h k).2.1.1.2.2.2⟩
  let z' : Fin 2 → T := fun i => ⟨ℓ fun k => z k i, eT.le (e1.ge (subset_adjoin _ _ ⟨i, rfl⟩))⟩
  have tr : Transcendental K (z' 0) := (transcendental_algebraMap_iff (algebraMap T Ω).injective).1
    (g.witt_algebra_condition 𝒰 E L K Ω e ℓ he hl hψ _ fun k => (h k).2.1.2.1).1
  have id : ∀ (F : Type) [Field F] (x : Spec (.of F) ⟶ Φ.T), spec (RingHom.id F) ≫ x = x := fun F _ x =>
    (congrArg (· ≫ x) (Spec.map_id _)).trans (Category.id_comp x)
  refine ⟨T, _, _, q', fun j => (O j).comap (algebraMap T Ω), p', z', G', ⟨⟨(cancel_epi (spec (algebraMap T Ω))).1 ?_,
    sum_vanishes_iff_on_uniqueness_sets _ (Eq.trans (congrArg _ (Set.ext fun w => ?_)) eT), ⟨_, tr⟩,
    ((hp 0).1 (Φ.π ⁻¹ᵁ ⟨_, (g.finite_field_condition_3 _).2.1⟩)).2 (.of_forall fun k => (h k).1.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2.2.2)⟩,
    fun j => (bounded_aeval_int _ 𝒰 E K e _ he E K e (fun _ => .id _) (.id _) _ _ _ he (fun _ => rfl)
      (fun k => ((h k).1.base j).trans (id _ _).symm) (hp 0) (hp j)).trans (id _ _),
    fun i j v => (ap _ 𝒰 E K e _ he _ _ (hp i) (v ▸ hp j)).exists.elim fun k v => (h k).1.injective v, fun j => ⟨fun c => ?_, fun f c v => ?_⟩,
    fun j => by_contra fun v => (((hp j.succ).1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).1 v).exists.elim
      fun k v => v ((h k).1.mem j)⟩,
    ⟨⟨sum_vanishes_iff_on_uniqueness_sets _ ((congrArg _ (Set.range_comp _ _).symm).trans (e1.symm.trans eT)), g1, (algebraMap T Ω).injective ?_, g2⟩, tr,
      fun j => (Ultrafilter.eventually_or.1 (.of_forall fun k => (h k).2.1.2.2 j)).imp
        (fun v w => Ultrafilter.eventually_not.1 v ((hO j _).1 w)) (lt j _ _ _ rfl)⟩, lift_compatibility_of_intertwining, hp 0⟩
  · rw [← Category.assoc, exi_122, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · exact ⟨fun ⟨x, ⟨f, v⟩, w⟩ => ⟨f, (eigenvalue_valuation_eq_of_integral_left_mul _ _).2 ⟨x, v, w⟩⟩, fun ⟨f, v⟩ => ((eigenvalue_valuation_eq_of_integral_left_mul _ _).1 v).imp fun _ v => ⟨⟨f, v.1⟩, v.2⟩⟩
  · obtain ⟨c, rfl⟩ := he.1 c
    exact (congrArg (· ∈ O j) (hψ c)).mpr ((hO j _).2 (.of_forall fun k => ((h k).1.derivation_minor_specialises j).1 _))
  · obtain ⟨c, rfl⟩ := he.1 c
    choose! w hw using fun k => ((h k).1.derivation_minor_specialises j).2 f (c k)
    replace v := (((hp j).2 f c).1 v).mono hw
    exact ((eigenvalue_valuation_eq_of_integral_left_mul _ _).1 ((hQ.2 f w).2 (v.mono fun _ => And.left))).imp fun x y => ⟨y.1, lt j x w c y.2 (v.mono fun _ => And.right)⟩
  · rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply]
    exact (level_subgroup_of_matrix_and_polynomial fun i k => z k i).trans ((hl.2 _).2 (.of_forall fun k => (h k).2.1.1.2.2.1))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
