namespace ChemPaperLib.Meta

inductive Domain
  | foundations | structure | quantumChemistry | thermodynamics | statisticalMechanics
  | kinetics | surfaceAndCatalysis | electrochemistry | materialsAndSolidState
  | organicAndInorganic | biochemistry | dynamics
  | analyticalChemistry | polymerAndSoftMatter | chemicalEngineering
  | spectroscopyAndPhotochemistry | nuclearAndRadiochemistry
  | computationalChemistry | environmentalAndGeochemistry | composition
  | megatheorems | «meta»
  deriving DecidableEq, Repr

inductive EntryKind
  | coreLibrary | paper | conjecture | comparator | megatheorem
  deriving DecidableEq, Repr

inductive ProofStatus
  | planned | inProgress | statementAudited | proved
  deriving DecidableEq, Repr

inductive AxiomProfile
  | standardOnly | megatheorems | pendingProof
  deriving DecidableEq, Repr

structure FormalizationMeta where
  id : String
  domain : Domain
  kind : EntryKind
  status : ProofStatus
  axioms : AxiomProfile
  reference : String := ""
  deriving DecidableEq, Repr

def FormalizationMeta.isKernelVerified (m : FormalizationMeta) : Bool :=
  m.status == .proved && m.axioms != .pendingProof

theorem isKernelVerified_proved_standard (m : FormalizationMeta)
    (hs : m.status = .proved) (ha : m.axioms = .standardOnly) :
    m.isKernelVerified = true := by
  simp [FormalizationMeta.isKernelVerified, hs, ha]
  <;> decide

theorem isKernelVerified_pending_false (m : FormalizationMeta) (ha : m.axioms = .pendingProof) :
    m.isKernelVerified = false := by
  simp [FormalizationMeta.isKernelVerified, ha]

end ChemPaperLib.Meta
