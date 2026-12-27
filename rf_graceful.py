#!/usr/bin/env python3
"""ResearchForge Math: verificadores de árboles graceful, separados de los bancos GTC restringidos."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'studies'/'graceful-tree-edge-audit'))
from cli import main
if __name__=='__main__':raise SystemExit(main())

