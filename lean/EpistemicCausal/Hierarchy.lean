/-
  Why the module keeps associational, interventional and counterfactual claims apart. Hand-written.

  Structural causal models with two binary variables `X`, `Y`, and exogenous `U`, `V`, independent fair coins. All four
  values of `(U, V)` are equally likely, so a probability is a count out of 4 (or out of the cases that fit the evidence).
  Two small pairs of models show that the levels of Pearl's hierarchy do not collapse:
  * same observations, different effect of an intervention;
  * same observations and same effects of every intervention, different counterfactuals.
  So no function of the lower level can give the answer at the higher one. The facts are well known (Pearl, Causality; Bareinboim et al.
  on the causal hierarchy); here they are checked by the kernel, independently of DUL.
-/
namespace EpistemicCausal.Hierarchy

/-- A mechanism for each variable. Each one may use the other variable; the models below are acyclic, because in each
of them one mechanism ignores its second argument, and evaluation goes in that order. -/
structure SCM where
  /-- `true` if `X` is determined before `Y`. -/
  xFirst : Bool
  /-- `x = fX y u v` (when `xFirst`, `y` is given as `false`, and must not matter). -/
  fX : Bool → Bool → Bool → Bool
  /-- `y = fY x u v` (when not `xFirst`, `x` is given as `false`). -/
  fY : Bool → Bool → Bool → Bool

/-- The values of `(X, Y)` for given exogenous values. -/
def SCM.solve (m : SCM) (u v : Bool) : Bool × Bool :=
  if m.xFirst then let x := m.fX false u v; (x, m.fY x u v)
  else let y := m.fY false u v; (m.fX y u v, y)

/-- Pearl's submodel for `do(X = a)`: the mechanism of `X` is replaced by a constant, that of `Y` is kept. -/
def SCM.doX (m : SCM) (a : Bool) : SCM := { m with fX := fun _ _ _ => a }

/-- The submodel for `do(Y = b)`. -/
def SCM.doY (m : SCM) (b : Bool) : SCM := { m with fY := fun _ _ _ => b }

/-- The four equally likely cases. -/
def cases : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The joint distribution of `(X, Y)`: in how many cases out of 4 it is `(x, y)`. -/
def SCM.obs (m : SCM) (x y : Bool) : Nat := (cases.filter fun c => m.solve c.1 c.2 == (x, y)).length

/-- Counterfactual: among the cases in which `X = x` and `Y = y` are observed, in how many would `Y` be `y'`, had `X` been `a`? -/
def SCM.cf (m : SCM) (x y a y' : Bool) : Nat :=
  (cases.filter fun c => m.solve c.1 c.2 == (x, y) && ((m.doX a).solve c.1 c.2).2 == y').length

/-- `X := U`, `Y := X`: the barometer reading taken as a cause of the storm. -/
def xCausesY : SCM := ⟨true, fun _ u _ => u, fun x _ _ => x⟩
/-- `X := U`, `Y := U`: a common cause, the pressure, of the reading and of the storm. -/
def commonCause : SCM := ⟨true, fun _ u _ => u, fun _ u _ => u⟩

/-- **Level 1 does not settle level 2.** The two models agree on all observations. Setting `X` changes `Y` in the first
one and not in the second. -/
theorem observation_does_not_settle_intervention :
    (∀ x y, xCausesY.obs x y = commonCause.obs x y) ∧
    (xCausesY.doX true).obs true true = 4 ∧ (commonCause.doX true).obs true true = 2 := by decide

/-- `X := U`, `Y := V`: `X` has no effect on `Y` in any case. -/
def noEffect : SCM := ⟨true, fun _ u _ => u, fun _ _ v => v⟩
/-- `X := U`, `Y := X xor V`: `X` decides `Y` in every case, in a direction that depends on `V`. -/
def hiddenEffect : SCM := ⟨true, fun _ u _ => u, fun x _ v => x != v⟩

/-- **Level 2 does not settle level 3.** The two models agree on all observations, and on the results of setting `X` or `Y`
to any value. Yet when `X` and `Y` are both observed true, `Y` would have been false without `X` always in the second
model and never in the first. So experiments on `X` and `Y` alone cannot tell whether `X` was the cause in a single case. -/
theorem intervention_does_not_settle_counterfactual :
    (∀ x y, noEffect.obs x y = hiddenEffect.obs x y) ∧
    (∀ a x y, (noEffect.doX a).obs x y = (hiddenEffect.doX a).obs x y) ∧
    (∀ b x y, (noEffect.doY b).obs x y = (hiddenEffect.doY b).obs x y) ∧
    noEffect.obs true true = 1 ∧ noEffect.cf true true false false = 0 ∧ hiddenEffect.cf true true false false = 1 := by decide

/-- In general: no rule computes the effect of `do(X = true)` from the observed distribution. -/
theorem no_rule_from_observation (rule : (Bool → Bool → Nat) → Nat)
    (h : ∀ m : SCM, rule m.obs = (m.doX true).obs true true) : False := by
  have e : xCausesY.obs = commonCause.obs := funext fun x => funext fun y => observation_does_not_settle_intervention.1 x y
  have h1 := h xCausesY
  rw [e, h commonCause] at h1
  exact absurd h1 (by decide)

end EpistemicCausal.Hierarchy
