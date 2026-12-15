module
public import P.PairedCoordinateIndex_M97412

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry ProperIntegralSchemeData

private theorem germ_function_field_eq {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : ProperIntegralSchemeData k}

private def differential_span_condition_3 (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem differential_span_condition_3.exists_bounded_local_ideal_expansion {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    differential_span_condition_3 x w 0 :=
  ⟨0, by simp⟩

private theorem differential_span_condition_3.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : differential_span_condition_3 x w ω₁) (h₂ : differential_span_condition_3 x w ω₂) : differential_span_condition_3 x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem differential_span_condition_3.fg_adjoin_and_is_transcendence_basis {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : differential_span_condition_3 x w ω₁) (h₂ : differential_span_condition_3 x w ω₂) : differential_span_condition_3 x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem differential_span_condition_3.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : differential_span_condition_3 x w ω) :
    differential_span_condition_3 x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem formal_series_relation_of_mem_adjoin {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, differential_span_condition_3 x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), formal_series_relation x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    differential_span_condition_3 x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact differential_span_condition_3.exists_bounded_local_ideal_expansion
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem stalk_differential_condition {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.exists_chart_for_parameter_fiber b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, differential_span_condition_3 x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    differential_span_condition_3 x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.exists_chart_for_parameter_fiber b).1 := (V.exists_chart_for_parameter_fiber b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      formal_series_relation x p := fun p hp => (V.chart_relation_iff b p).2 hp x hxb
  have h_loc_2874 : ∀ r : Γ(V.X, (V.exists_chart_for_parameter_fiber b).1), differential_span_condition_3 x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine formal_series_relation_of_mem_adjoin hg hadj ((V.chart_relation_iff b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, germ_function_field_eq hz hxb r⟩
  let : Algebra Γ(V.X, (V.exists_chart_for_parameter_fiber b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, wed_100⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at wed_100
  have h_le_13 := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) wed_100
  rw [map_mul] at h_le_13 hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← h_le_13, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((h_loc_2874 r).fg_adjoin_and_is_transcendence_basis ((h_loc_2874 s).smul a)).smul v

private theorem exists_affine_coordinate_neighborhood [NumberField k] (h_inj_100 : local_coordinates_span_differentials)
    (V : ProperIntegralSchemeData k) (D : V.X.IdealSheafData) (hD : ideal_sheaf_condition_2 D) (x' : V.X)
    (nonvanishing_on_closed_ball_of_frequently : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        differential_span_condition_3 x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, h_arg_13461, h_loc_16229⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := h_inj_100 k V x' nonvanishing_on_closed_ball_of_frequently n _ h_arg_13461
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.exists_chart_mem x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.mem_chart_iff_exists_polynomial b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.exists_chart_for_parameter_fiber b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, h_loc_16229, ?_⟩
  · exact (U.1.isOpen.inter (V.exists_chart_for_parameter_fiber b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have h_loc_13692 : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine stalk_differential_condition hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (h_loc_13692 i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, germ_function_field_eq (hO i j) (h_loc_13692 i j), germ_function_field_eq hy hxU]

theorem exists_finite_ideal_sheaf_family (h_le_822 : exists_closed_specialization_in_open)
    (h_inj_100 : local_coordinates_span_differentials) {k : Type} [Field k] [NumberField k]
    (V : ProperIntegralSchemeData k) (D : V.X.IdealSheafData) (hD : ideal_sheaf_condition_2 D) :
    ∃ (t : ℕ) (u : Fin t → V.K), ideal_sheaf_tuple_condition D u := by
  choose U f J W h_loc_22970 hxW hWU h_loc_16229 hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => exists_affine_coordinate_neighborhood h_inj_100 V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.exists_chart_for_parameter_fiber b).1 : Set V.X) := by
      ext x
      simpa using V.exists_chart_mem x
    rw [this]
    exact isCompact_iUnion fun b => (V.exists_chart_for_parameter_fiber b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', nonvanishing_on_closed_ball_of_frequently⟩ := h_le_822 k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', nonvanishing_on_closed_ball_of_frequently⟩, hxx'.mem_open (h_loc_22970 _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W h_loc_22970 hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, h_loc_16229 p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact germ_function_field_eq (X := V.X) _ _ _

end w_arith.V.SchemeSetting_1
