import P.PlaneInterpolationBound_M47675
import P.LevelLeOfParameterSubset_M57282

namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry Eff_100 int_106.EffectiveFaltings_1 MonObj Obj

variable {K : Equ_100} [NumberField K]

noncomputable abbrev localRing_1 (w : Pad_200 K) : ValuationSubring K := (w.valuation K).valuationSubring

def abelian_variety_condition_2 (A : Abe_100 K) (w : Pad_200 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing_1 w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap_1 (localRing_1 w).subtype)).mapGrp.obj G)

def finite_place_subring_valuation_extension : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (w : Pad_200 K), abelian_variety_condition_2 A w → iterated_derivative_bound A w

noncomputable def finite_place_subring {p : ℕ} [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) : ValuationSubring Alg_100 :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem mem_finite_place_subring_iff {p : ℕ} [Fact p.Prime] {e : Alg_100 →+* PadicAlgCl p} {z : Alg_100} : z ∈ finite_place_subring e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem mem_maximal_ideal_iff_norm_lt_one_1 {p : ℕ} [Fact p.Prime] {e : Alg_100 →+* PadicAlgCl p} {z : finite_place_subring e} :
    z ∈ IsLocalRing.maximalIdeal (finite_place_subring e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem residue_group_base_change {O : ValuationSubring K} {A : Abe_100 K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specMap_1 O.subtype)).mapGrp.obj G) {R : ValuationSubring Alg_100} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K Alg_100).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K Alg_100) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : Alg_100 →+* Alg_100) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (induced_scheme_morphism_1 ρ h ≫ x) = induced_scheme_morphism_1 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (specMap_1 O.subtype)
  let κ : (Over.map (specMap_1 O.subtype)).obj (spec (algebraMap K Alg_100)) ⟶ spec a :=
    Over.homMk (specMap_1 R.subtype) ((chart_comp _ _).symm.trans ((congrArg map_aeval_eq_zero_of_ker_le ha).trans (chart_comp _ _)))
  have : IsDominant (specMap_1 R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (specMap_1 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = map_aeval_eq_zero_of_ker_le (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (chart_comp _ _).symm)
      obtain ⟨Q, hQ⟩ := exists_common_number_field G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := exists_bounded_germ_functional (Q ≫ G.X.hom)
      have w' : map_aeval_eq_zero_of_ker_le (R.subtype.comp a') = map_aeval_eq_zero_of_ker_le (R.subtype.comp a) := by
        rw [← w, hQ, chart_comp, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (linearized_chart_injective w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ induced_scheme_morphism_1 ρ h = (Over.map _).map (induced_scheme_morphism_1 g h') ≫ κ :=
      Over.OverMorphism.ext ((chart_comp _ _).symm.trans ((congrArg map_aeval_eq_zero_of_ker_le e).trans (chart_comp _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem iterated_derivative_bound_of_abelian_condition : finite_place_subring_valuation_extension := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [padic_automorphism_condition, pow_one] at hg
  have hw : w = int_106.Int_102.pol_102 (E.e.comp (algebraMap K Alg_100)) := by
    ext z
    exact E.above z
  let a : localRing_1 w →+* finite_place_subring E.e := ((algebraMap K Alg_100).comp (localRing_1 w).subtype).codRestrict _ fun z =>
    (int_106.Int_102.valuation_le_one_iff_norm_le_one_1 (E.e.comp (algebraMap K Alg_100))).1 (hw ▸ z.2)
  let ρ : finite_place_subring E.e →+* finite_place_subring E.e := ((g.1 : Alg_100 →+* Alg_100).comp (finite_place_subring E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (mem_finite_place_subring_iff.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, lie_bracket_intertwining⟩, nat⟩ := residue_group_base_change φ (a := a) rfl
  obtain ⟨x, hx⟩ := lie_bracket_intertwining P.hom
  have e : j (induced_scheme_morphism_1 ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (automorphism_fixes_base_map g) rfl, hx]
    rfl
  have one := torsion_eq_one_of_reduction (P := induced_scheme_morphism_1 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using mem_maximal_ideal_iff_norm_lt_one_1.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((chart_comp _ _).symm.trans (congrArg map_aeval_eq_zero_of_ker_le (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (mem_maximal_ideal_iff_norm_lt_one_1.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end NumberFieldEmbeddings_1
