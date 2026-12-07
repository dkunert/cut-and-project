.PHONY: all run clean

PYTHON := python3

all: run

run:
	$(PYTHON) verify_paper.py
	$(PYTHON) verify_offsets_and_gaps.py

clean:
	rm -rf venv __pycache__
